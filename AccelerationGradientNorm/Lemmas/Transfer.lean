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

theorem transfer_fixed_bound (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (h : HasEndpoints L C p) (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = r ∧
      limsup (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^p) * performance β L false n)
        (atTop ⊓ Filter.principal S) ≤ ENNReal.ofReal (C * (2:ℝ)^p * ((1+r)/(1-r))^p) := by
  let e := (1-r)/(1+r)
  have he : 0 < e := div_pos (by linarith) (by linarith)
  have he' : e < 1 := (div_lt_one (by linarith : 0 < 1+r)).mpr (by linarith)
  let m (k : ℕ) := ⌈e * 2^k⌉₊
  obtain ⟨β,hβ⟩ := embed_epochs L C p hL hC hp h m (ceil_bounds he he'.le)
  refine ⟨β, goodEpochs m, ?_, limsup_le_of_le ?_ ?_⟩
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

theorem transfer_one_bound (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (h : HasEndpoints L C p) (ω : ℕ → ℝ) (hm : Monotone ω)
    (hw : ∀ n, 1 ≤ ω n) (ht : Tendsto ω atTop atTop) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = 1 ∧
      ∀ n ∈ S, 0 < n ∧ performance β L false n ≤ ENNReal.ofReal (ω n / (n:ℝ)^p) := by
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
  obtain ⟨β,hβ⟩ := embed_epochs L C p hL hC hp h m hm'
  obtain ⟨K,hK⟩ := eventually_atTop.1 (he0.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨β,goodEpochs m ∩ Set.Ici (2^K),density_full m hm' hm0 _, ?_⟩
  rintro n ⟨⟨k,hk,hn⟩,hN⟩
  have hkn : 2^k ≤ n := by omega
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hkn
  have hKk : K ≤ k := by
    change 2^K ≤ n at hN
    by_contra! hlt
    exact hn.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) hlt).trans hN)
  refine ⟨hn0,(hβ k n hk hn).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [le_div_iff₀ (by positivity), mul_comm]
  have hmk : e k * 2^k ≤ (m k : ℝ) := by
    unfold m
    rw [min_eq_left (hK k hKk).le]
    exact Nat.le_ceil _
  refine (epoch_rate hC hp (he k) hn hmk).trans ?_
  change A / ((A / ω (2^k)) ^ p⁻¹) ^ p ≤ ω n
  rw [Real.rpow_inv_rpow (div_pos hA (hw' _)).le hp.ne',
    div_div_cancel₀ hA.ne']
  exact hm hkn

end AccelerationGradientNorm
end
