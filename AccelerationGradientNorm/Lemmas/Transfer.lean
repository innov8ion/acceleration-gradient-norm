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
        (atTop ⊓ Filter.principal S) ≤ ENNReal.ofReal (C * (2:ℝ)^p * ((1+r)/(1-r))^p) := by sorry

/-- Density-one transfer retaining only repeated endpoints and remembering the restart rows. -/
theorem explicit_density (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (A₀ : ℕ → ℕ → ℕ → ℝ) (h : Rate A₀ L C p) (ω : ℕ → ℝ) (hm : Monotone ω)
    (hw : ∀ n, 1 ≤ ω n) (ht : Tendsto ω atTop atTop) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), β = rows A₀ (lengths C p ω) ∧ lowerDensity S = 1 ∧
      (∀ k : ℕ, ∃ a : ℕ → ℕ → ℝ, performance a L false 1 ≤ performance β L false (2^k)) ∧
      ∀ n ∈ S, 0 < n ∧ record β n = record β (n-1) ∧ performance β L false n ≤ ENNReal.ofReal (ω n / (n:ℝ)^p) := by sorry

end Schedule

theorem transfer_fixed_bound (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (h : HasEndpoints L C p) (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = r ∧
      limsup (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^p) * performance β L false n)
        (atTop ⊓ Filter.principal S) ≤ ENNReal.ofReal (C * (2:ℝ)^p * ((1+r)/(1-r))^p) := by sorry

/-- Density-one transfer retaining only repeated endpoints and remembering the restart rows. -/
theorem transfer_restarts (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (h : HasEndpoints L C p) (ω : ℕ → ℝ) (hm : Monotone ω)
    (hw : ∀ n, 1 ≤ ω n) (ht : Tendsto ω atTop atTop) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = 1 ∧
      (∀ k : ℕ, ∃ a : ℕ → ℕ → ℝ, performance a L false 1 ≤ performance β L false (2^k)) ∧
      ∀ n ∈ S, 0 < n ∧ record β n = record β (n-1) ∧ performance β L false n ≤ ENNReal.ofReal (ω n / (n:ℝ)^p) := by sorry

theorem transfer_one_bound (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (h : HasEndpoints L C p) (ω : ℕ → ℝ) (hm : Monotone ω)
    (hw : ∀ n, 1 ≤ ω n) (ht : Tendsto ω atTop atTop) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = 1 ∧
      ∀ n ∈ S, 0 < n ∧ performance β L false n ≤ ENNReal.ofReal (ω n / (n:ℝ)^p) := by
  obtain ⟨β,S,hS,_,hs⟩ := transfer_restarts L C p hL hC hp h ω hm hw ht
  exact ⟨β,S,hS,fun n hn => ⟨(hs n hn).1,(hs n hn).2.2⟩⟩

end AccelerationGradientNorm
end
