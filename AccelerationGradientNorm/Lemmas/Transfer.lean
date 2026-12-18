module

public import AccelerationGradientNorm.Lemmas.Embedding
public import AccelerationGradientNorm.Lemmas.Density

public section
noncomputable section
open Filter
open scoped ENNReal Topology
namespace AccelerationGradientNorm

-- The same comparison works with a fixed fraction or one chosen per epoch.
private theorem epoch_rate {C p e : ℝ} (hC : 0 < C) (hp : 0 < p) (he : 0 < e)
    {k n m : ℕ} (hn : n < 2^(k+1)) (hm : e * 2^k ≤ (m:ℝ)) :
    (n:ℝ)^p * (C / ((m:ℝ)+1)^p) ≤ C * (2:ℝ)^p / e^p := by
  have h : (n:ℝ) * e ≤ 2 * ((m:ℝ)+1) := by
    have hn' : (n:ℝ) < 2^(k+1) := by exact_mod_cast hn
    rw [pow_succ] at hn'
    nlinarith [mul_lt_mul_of_pos_right hn' he]
  have hpow := Real.rpow_le_rpow (by positivity) h hp.le
  rw [Real.mul_rpow (by positivity) he.le, Real.mul_rpow (by norm_num) (by positivity)] at hpow
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hpow hC.le]

private theorem ceil_bounds {e : ℝ} (he : 0 < e) (he' : e ≤ 1) (k : ℕ) :
    1 ≤ ⌈e * 2^k⌉₊ ∧ ⌈e * 2^k⌉₊ ≤ 2^k := by
  refine ⟨Nat.ceil_pos.mpr (by positivity), Nat.ceil_le.mpr ?_⟩
  push_cast
  exact mul_le_of_le_one_left (by positivity) he'

/-- Appendix E, proportion of positions strictly after the endpoint in a fixed-density epoch. -/
theorem reproduced_fraction (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    Tendsto (fun k : ℕ =>
      (((2^k - ⌈(1-r)/(1+r) * (2:ℝ)^k⌉₊ : ℕ) : ℝ) / 2^k)) atTop (𝓝 (2*r/(1+r))) := by
  let e := (1-r)/(1+r)
  have he : 0 < e := div_pos (by linarith) (by linarith)
  have he' : e < 1 := (div_lt_one (by linarith : 0 < 1+r)).mpr (by linarith)
  have ht := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have hl := (tendsto_const_nhds (x := 1-e)).sub ht
  rw [sub_zero,show 1-e = 2*r/(1+r) by unfold e; field_simp; ring] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
  · intro k
    have hm := (ceil_bounds he he'.le k).2
    dsimp only
    rw [Nat.cast_sub hm, Nat.cast_pow, Nat.cast_ofNat, ← show 1-e = 2*r/(1+r) by unfold e; field_simp; ring]
    rw [le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ e*2^k by positivity)]
  · intro k
    have hm := (ceil_bounds he he'.le k).2
    dsimp only
    rw [Nat.cast_sub hm, Nat.cast_pow, Nat.cast_ofNat, ← show 1-e = 2*r/(1+r) by unfold e; field_simp; ring]
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.le_ceil (e*2^k)]

namespace Schedule
open OG

theorem explicit_fixed (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (A₀ : ℕ → ℕ → ℕ → ℝ) (h : Rate A₀ L C p) (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), β = rows A₀ (fun k => ⌈(1-r)/(1+r) * 2^k⌉₊) ∧ lowerDensity S = r ∧
      limsup (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^p) * performance β L false n)
        (atTop ⊓ Filter.principal S) ≤ ENNReal.ofReal (C * (2:ℝ)^p * ((1+r)/(1-r))^p) := by
  let e := (1-r)/(1+r)
  have he : 0 < e := div_pos (by linarith) (by linarith)
  have he' : e < 1 := (div_lt_one (by linarith : 0 < 1+r)).mpr (by linarith)
  let m (k : ℕ) := ⌈e * 2^k⌉₊
  obtain ⟨β,eq,hβ⟩ := explicit_epochs L C p hL hC hp A₀ h m (ceil_bounds he he'.le)
  refine ⟨β, goodEpochs m, eq, ?_, limsup_le_of_le ?_ ?_⟩
  · rw [show lowerDensity (goodEpochs m) = _ from density_fixed e he he']
    unfold e
    field_simp
    ring
  · isBoundedDefault
  rw [eventually_inf_principal]
  filter_upwards with n hn
  obtain ⟨k,hk,hn⟩ := hn
  refine (mul_le_mul_right (hβ k n hk hn) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hrate := epoch_rate hC hp he hn (Nat.le_ceil (e * 2^k))
  have hi : (1+r)/(1-r) = e⁻¹ := by simp [e]
  rw [hi, Real.inv_rpow he.le, ← div_eq_mul_inv]
  exact hrate

/-- Density-one transfer retaining only repeated endpoints and remembering the restart rows. -/
theorem explicit_density (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (A₀ : ℕ → ℕ → ℕ → ℝ) (h : Rate A₀ L C p) (ω : ℕ → ℝ) (hm : Monotone ω)
    (hw : ∀ n, 1 ≤ ω n) (ht : Tendsto ω atTop atTop) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), β = rows A₀ (lengths C p ω) ∧ lowerDensity S = 1 ∧
      (∀ k : ℕ, ∃ a : ℕ → ℕ → ℝ, performance a L false 1 ≤ performance β L false (2^k)) ∧
      ∀ n ∈ S, 0 < n ∧ record β n = record β (n-1) ∧ performance β L false n ≤ ENNReal.ofReal (ω n / (n:ℝ)^p) := by
  let A := C * (2:ℝ)^p
  have hA : 0 < A := by unfold A; positivity
  let e (k : ℕ) := (A / ω (2^k)) ^ p⁻¹
  have hw' (i : ℕ) : 0 < ω i := lt_of_lt_of_le zero_lt_one (hw i)
  have he (k : ℕ) : 0 < e k :=
    Real.rpow_pos_of_pos (div_pos hA (hw' _)) _
  have he0 : Tendsto e atTop (𝓝 0) := by
    have ht' := ht.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
    have hv := (tendsto_const_nhds (x := A)).div_atTop ht'
    have hu := hv.rpow_const (p := p⁻¹) (Or.inr (by positivity))
    rw [Real.zero_rpow (by positivity : p⁻¹ ≠ 0)] at hu
    exact hu
  let m (k : ℕ) := ⌈min (e k) 1 * 2^k⌉₊
  have hm' (k : ℕ) : 1 ≤ m k ∧ m k ≤ 2^k :=
    ceil_bounds (lt_min (he k) zero_lt_one) (min_le_right _ _) k
  have hm0 : Tendsto (fun k => (m k : ℝ) / (2:ℝ)^k) atTop (𝓝 0) := by
    have ht' := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
    have hu := he0.add ht'
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun k => by dsimp; positivity) (fun k => ?_)
    change (m k : ℝ) / (2:ℝ)^k ≤ e k + 1 / (2:ℝ)^k
    rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    exact (Nat.ceil_lt_add_one (mul_nonneg (le_min (he k).le zero_le_one)
      (by positivity : (0:ℝ) ≤ 2^k))).le.trans
        (add_le_add_left (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) _)
  -- Exclude the first endpoint so that every retained row is a copy.
  let d (k : ℕ) := min (m k + 1) (2^k)
  have hd (k : ℕ) : 1 ≤ d k ∧ d k ≤ 2^k :=
    ⟨le_min (by omega) (by exact Nat.one_le_pow _ _ (by decide)), min_le_right _ _⟩
  have hd0 : Tendsto (fun k => (d k : ℝ) / (2:ℝ)^k) atTop (𝓝 0) := by
    have hu := hm0.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)))
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun k => by dsimp; positivity) (fun k => ?_)
    simp only [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (min_le_left (m k + 1) (2^k))) (by positivity)
  obtain ⟨β,eq,hfirst,hstall,hβ⟩ := explicit_restarts L C p hL hC hp A₀ h m hm'
  obtain ⟨K,hK⟩ := eventually_atTop.1
    ((he0.eventually_lt_const zero_lt_one).and (hm0.eventually_lt_const zero_lt_one))
  refine ⟨β,goodEpochs d ∩ Set.Ici (2^K),eq,density_full d hd hd0 _, hfirst, ?_⟩
  rintro n ⟨⟨k,hk,hn⟩,hN⟩
  have hkn : 2^k ≤ n := by omega
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hkn
  have hKk : K ≤ k := by
    change 2^K ≤ n at hN
    by_contra! hlt
    exact hn.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) hlt).trans hN)
  have hmklt : m k < 2^k := by
    exact_mod_cast (div_lt_one (by positivity : (0:ℝ) < 2^k)).mp (hK k hKk).2
  unfold d at hk
  rw [min_eq_left hmklt, Nat.add_sub_cancel] at hk
  refine ⟨hn0,hstall k n hk hn,(hβ k n (by omega) hn).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [le_div_iff₀ (by positivity), mul_comm]
  have hmk : e k * 2^k ≤ (m k : ℝ) := by
    unfold m
    rw [min_eq_left (hK k hKk).1.le]
    exact Nat.le_ceil _
  refine (epoch_rate hC hp (he k) hn hmk).trans ?_
  change A / ((A / ω (2^k)) ^ p⁻¹) ^ p ≤ ω n
  rw [Real.rpow_inv_rpow (div_pos hA (hw' _)).le hp.ne',
    div_div_cancel₀ hA.ne']
  exact hm hkn

end Schedule

theorem transfer_fixed_bound (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (h : HasEndpoints L C p) (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = r ∧
      limsup (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^p) * performance β L false n)
        (atTop ⊓ Filter.principal S) ≤ ENNReal.ofReal (C * (2:ℝ)^p * ((1+r)/(1-r))^p) := by
  obtain ⟨A,ha⟩ := Schedule.pick h
  obtain ⟨β,S,_,hs⟩ := Schedule.explicit_fixed L C p hL hC hp A ha r hr hr'
  exact ⟨β,S,hs⟩

/-- Density-one transfer retaining only repeated endpoints and remembering the restart rows. -/
theorem transfer_restarts (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (h : HasEndpoints L C p) (ω : ℕ → ℝ) (hm : Monotone ω)
    (hw : ∀ n, 1 ≤ ω n) (ht : Tendsto ω atTop atTop) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = 1 ∧
      (∀ k : ℕ, ∃ a : ℕ → ℕ → ℝ, performance a L false 1 ≤ performance β L false (2^k)) ∧
      ∀ n ∈ S, 0 < n ∧ record β n = record β (n-1) ∧ performance β L false n ≤ ENNReal.ofReal (ω n / (n:ℝ)^p) := by
  obtain ⟨A,ha⟩ := Schedule.pick h
  obtain ⟨β,S,_,hs⟩ := Schedule.explicit_density L C p hL hC hp A ha ω hm hw ht
  exact ⟨β,S,hs⟩

theorem transfer_one_bound (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (h : HasEndpoints L C p) (ω : ℕ → ℝ) (hm : Monotone ω)
    (hw : ∀ n, 1 ≤ ω n) (ht : Tendsto ω atTop atTop) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = 1 ∧
      ∀ n ∈ S, 0 < n ∧ performance β L false n ≤ ENNReal.ofReal (ω n / (n:ℝ)^p) := by
  obtain ⟨β,S,hS,_,hs⟩ := transfer_restarts L C p hL hC hp h ω hm hw ht
  exact ⟨β,S,hS,fun n hn => ⟨(hs n hn).1,(hs n hn).2.2⟩⟩

end AccelerationGradientNorm
end
