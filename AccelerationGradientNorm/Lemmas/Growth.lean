module

public import AccelerationGradientNorm.Basic

public section
noncomputable section
open Filter Topology
open scoped ENNReal
namespace AccelerationGradientNorm

/-- For γ > 0 and a above the positive fixed point, 1 + √(γa) is strictly
below a. The second inequality controls the change of the square root above a. -/
private lemma growth_gap {γ a : ℝ} (hγ : 0 < γ) (ha : root γ < a) :
    1 + Real.sqrt (γ * a) < a ∧ γ ≤ 2 * Real.sqrt (γ * a) := by
  unfold root at ha
  have hs := Real.sqrt_nonneg (γ^2 + 4*γ)
  have hlarge : 1 + γ / 2 < a := by linarith
  have ha0 : 0 < a := by linarith
  constructor
  · have hd : Real.sqrt (γ^2 + 4*γ) < 2*a - (2+γ) := by linarith
    have hd' := (Real.sqrt_lt (by positivity) (by linarith)).mp hd
    have hlt : γ * a < (a-1)^2 := by linarith
    have := (Real.sqrt_lt (by positivity) (by linarith : 0 ≤ a - 1)).mpr hlt
    linarith
  · have hsq : (γ / 2)^2 ≤ γ * a := by
      nlinarith [mul_pos hγ (show 0 < a - γ/2 by linarith)]
    linarith [Real.le_sqrt_of_sq_le hsq]

/-- If γ > 0, 0 ≤ a ≤ u and γ ≤ 2√(γa), the increase from √(γa) to √(γu)
is at most u − a. -/
private lemma growth_drift {γ a u : ℝ} (hγ : 0 < γ) (ha : 0 ≤ a) (hu : a ≤ u)
    (hs : γ ≤ 2 * Real.sqrt (γ * a)) :
    Real.sqrt (γ * u) ≤ (u-a) + Real.sqrt (γ * a) := by
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (sub_nonneg.mpr hu) (Real.sqrt_nonneg _), ?_⟩
  nlinarith only [sq_nonneg (u-a), Real.sq_sqrt (mul_nonneg hγ.le ha),
    mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hu)]

/-- For fixed η > 0, a nonnegative sequence cannot decrease by at least
η/(n+1) at every step n from some index onward. -/
private lemma no_harmonic_descent (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    {η : ℝ} (hη : 0 < η) (N : ℕ)
    (h : ∀ n ≥ N, u (n+1) ≤ u n - η / (n+1 : ℝ)) : False := by
  let H (n : ℕ) := ∑ i ∈ Finset.range n, (1 / (i + 1 : ℝ))
  have bound (n : ℕ) (hn : N ≤ n) : u n + η * H n ≤ u N + η * H N := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have hH : H (n+1) = H n + 1 / (n+1 : ℝ) := Finset.sum_range_succ _ _
      rw [hH, mul_add, ← mul_div_assoc, mul_one]
      linarith [h n hn]
  have hH : Tendsto H atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨n, hn, hn'⟩ := ((eventually_ge_atTop N).and
    (hH.eventually (eventually_gt_atTop ((u N + η * H N) / η)))).exists
  linarith [bound n hn, hu n, (div_lt_iff₀ hη).mp hn']

/-- Lemma 8. The limsup upper bound in its eventual form for every strict majorant. -/
theorem scalar_growth_bound (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) (hm : Monotone B)
    (γ : ℝ) (hγ : 0 < γ)
    (h : ∀ᶠ n in atTop, B (n+1) - B n ≤ 1 + Real.sqrt (γ * (B n + 1/2) / (n+1 : ℝ))) :
    ∀ a : ℝ, root γ < a → ∀ᶠ n : ℕ in atTop, (B n + 1/2) / n ≤ a := by
  intro a ha
  obtain ⟨hgap, hs⟩ := growth_gap hγ ha
  have ha0 : 0 ≤ a := by linarith [Real.sqrt_nonneg (γ * a)]
  let u (n : ℕ) := (B n + 1/2) / n
  have hu (n : ℕ) : 0 ≤ u n := by
    have hbn := (hB 0).trans (hm (Nat.zero_le n))
    unfold u
    positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop 0))
  have step (n : ℕ) (hn : N ≤ n) :
      u (n+1) ≤ ((n : ℝ) * u n + (1 + Real.sqrt (γ * u n))) / (n+1 : ℝ) := by
    obtain ⟨hi, hn0⟩ := hN n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
    have he : (n : ℝ) * u n = B n + 1/2 := mul_div_cancel₀ _ hn'.ne'
    have harg : γ * (B n + 1/2) / (n+1 : ℝ) ≤ γ * u n := by
      rw [div_le_iff₀ (by positivity), ← he]
      nlinarith only [mul_nonneg hγ.le (hu n)]
    change (B (n+1) + 1/2) / ((↑(n+1) : ℝ)) ≤ _
    rw [Nat.cast_add, Nat.cast_one, he]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [Real.sqrt_le_sqrt harg]
  -- A first entry below the threshold exists by harmonic divergence.
  have hit : ∃ k ≥ N, u k ≤ a := by
    by_contra! habove
    apply no_harmonic_descent u hu (show 0 < a - (1 + Real.sqrt (γ*a)) by linarith) N
    intro n hn
    refine (step n hn).trans ?_
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ (by positivity)]
    linarith [growth_drift hγ ha0 (habove n hn).le hs]
  -- Once reached, the threshold is invariant under the averaging step.
  obtain ⟨k, hk, hk'⟩ := hit
  refine eventually_atTop.2 ⟨k, ?_⟩
  intro n hn
  change u n ≤ a
  induction n, hn using Nat.le_induction with
  | base => exact hk'
  | succ n hn ih =>
    refine (step n (hk.trans hn)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith [Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ih hγ.le),
      mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α := ℝ) n)]

end AccelerationGradientNorm
end
