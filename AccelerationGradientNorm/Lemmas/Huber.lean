module

public import AccelerationGradientNorm.Basic

public section
noncomputable section
open Filter Topology
open scoped ENNReal
namespace AccelerationGradientNorm

/-- One-sided Huber function, quadratic on y ≤ δ and affine on y ≥ δ. -/
private def huber (δ y : ℝ) : ℝ :=
  if y ≤ δ then y^2 / 2 else δ * y - δ^2 / 2

private lemma huber_right {δ y : ℝ} (h : δ ≤ y) : huber δ y = δ * y - δ^2 / 2 := by
  rcases h.eq_or_lt with rfl | hlt
  · simp only [huber, ite_eq_left le_rfl]
    ring
  · exact ite_eq_right (not_le.mpr hlt)

private lemma huber_deriv (δ x : ℝ) : HasDerivAt (huber δ) (min x δ) x := by
  have left (hx : x ≤ δ) : HasDerivWithinAt (huber δ) x (Set.Iic δ) x := by
    have h : HasDerivAt (fun y : ℝ => y^2 / 2) x x := by
      simpa using ((hasDerivAt_id' x).pow 2).div_const (2 : ℝ)
    exact h.hasDerivWithinAt.congr_of_mem (fun _ hy => ite_eq_left hy) hx
  have right (hx : δ ≤ x) : HasDerivWithinAt (huber δ) δ (Set.Ici δ) x := by
    have h : HasDerivAt (fun y : ℝ => δ * y - δ^2 / 2) δ x := by
      simpa using ((hasDerivAt_id' x).const_mul δ).sub_const (δ^2 / 2)
    exact h.hasDerivWithinAt.congr_of_mem (fun _ hy => huber_right hy) hx
  rcases lt_trichotomy x δ with h | rfl | h
  · rw [min_eq_left h.le]
    exact (left h.le).hasDerivAt (Iic_mem_nhds h)
  · rw [min_self]
    simpa only [Set.Iic_union_Ici, hasDerivWithinAt_univ] using
      (left le_rfl).union (right le_rfl)
  · rw [min_eq_right h.le]
    exact (right h.le).hasDerivAt (Ici_mem_nhds h)

private theorem huber_shape (δ : ℝ) :
    ConvexOn ℝ Set.univ (huber δ) ∧
    (∀ y, HasGradientAt (huber δ) (min y δ) y) ∧
    (∀ y w : ℝ, ‖min y δ - min w δ‖ ≤ ‖y - w‖) := by
  refine ⟨?_, fun y => by simpa using (huber_deriv δ y).hasGradientAt, ?_⟩
  · apply MonotoneOn.convexOn_of_deriv convex_univ
    · exact fun y _ => (huber_deriv δ y).continuousAt.continuousWithinAt
    · exact fun y _ => (huber_deriv δ y).differentiableAt.differentiableWithinAt
    · intro y _ w _ hyw
      rw [(huber_deriv δ y).deriv, (huber_deriv δ w).deriv]
      exact min_le_min hyw le_rfl
  · intro y w
    simpa [Real.norm_eq_abs] using abs_min_sub_min_le_max y δ w δ

/-- One step of the Huber recurrence after a prefix on the plateau. -/
theorem plateau_position (β : ℕ → ℕ → ℝ) (L δ : ℝ) (hL : 0 < L) (x : ℕ → ℝ)
    (k : ℕ) (hx : x 0 = 1)
    (step : x k = x 0 - (1/L) • ∑ i ∈ Finset.range k, β i k • (L * min (x i) δ))
    (prior : ∀ i < k, δ ≤ x i) :
    x k = 1 - δ * ∑ i ∈ Finset.range k, β i k := by
  have hs : (∑ i ∈ Finset.range k, β i k • (L * min (x i) δ)) =
      (∑ i ∈ Finset.range k, β i k) * (L * δ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [min_eq_right (prior i (Finset.mem_range.mp hi)), smul_eq_mul]
  rw [step, hx, hs, smul_eq_mul]
  field_simp

private lemma huber_row_le (β : ℕ → ℕ → ℝ) {i n : ℕ} (hi : i ≤ n) :
    (∑ j ∈ Finset.range i, β j i) ≤ record β n :=
  Finset.le_sup' (fun k => ∑ j ∈ Finset.range k, β j k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- Largest displacement from one with positive threshold and the prefix on the plateau. -/
theorem plateau_displacement (β : ℕ → ℕ → ℝ) (L δ : ℝ) (hL : 0 < L) (hδ : 0 < δ)
    (x : ℕ → ℝ) (N : ℕ) (hx : x 0 = 1)
    (step : ∀ k ≤ N, x k = x 0 - (1/L) • ∑ i ∈ Finset.range k, β i k • (L * min (x i) δ))
    (prior : ∀ i < N, δ ≤ x i) :
    IsGreatest ((fun k => 1 - x k) '' Set.Iic N) (δ * record β N) := by
  have pos (k : ℕ) (hk : k ≤ N) : 1 - x k = δ * ∑ i ∈ Finset.range k, β i k := by
    rw [plateau_position β L δ hL x k hx (step k hk) (fun i hi => prior i (hi.trans_le hk))]
    ring
  constructor
  · obtain ⟨k,hk,he⟩ := Finset.exists_mem_eq_sup'
      (Finset.nonempty_range_add_one (n := N)) (fun k => ∑ i ∈ Finset.range k, β i k)
    have hl := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    exact ⟨k,hl,(pos k hl).trans (congrArg (δ * ·) he.symm)⟩
  · rintro _ ⟨k,hk,rfl⟩
    change k ≤ N at hk
    change 1 - x k ≤ _
    rw [pos k hk]
    exact mul_le_mul_of_nonneg_left (huber_row_le β hk) hδ.le

/-- For L > 0, a nonnegative upper bound R on the row sums strictly before N
suffices. The last row sum may exceed R. For δ = 1/(R+1), the final gradient
divided by Lδ is the minimum of 1 and x_N/δ. The initial gap is Lδ²(R+1/2). -/
private lemma huber_bound (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (N : ℕ) (R : ℝ) (hR : 0 ≤ R)
    (cap : ∀ i < N, (∑ j ∈ Finset.range i, β j i) ≤ R) :
    ENNReal.ofReal ((min (R + 1 - ∑ i ∈ Finset.range N, β i N) 1)^2 / (R + 1/2)) ≤
      performance β L b N := by
  let δ := 1 / (R + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ * (R + 1) = 1 := one_div_mul_cancel (by positivity)
  have hdle : δ ≤ 1 := by nlinarith [mul_nonneg hd.le hR]
  let x (k : ℕ) := δ * (R + 1 - ∑ i ∈ Finset.range k, β i k)
  have h0 : x 0 = 1 := by simpa [x] using hd1
  have before (i : ℕ) (hi : i < N) : min (x i) δ = δ := by
    apply min_eq_right
    exact le_mul_of_one_le_right hd.le (by linarith [cap i hi])
  let f (y : ℝ) := L * huber δ y
  have deriv_f (y : ℝ) : HasDerivAt f (L * min y δ) y := (huber_deriv δ y).const_mul L
  have gap : f (x 0) - f 0 = L * δ^2 * (R + 1/2) := by
    rw [h0]
    simp only [f, huber_right hdle, show huber δ 0 = 0 by simp [huber, hd.le]]
    linear_combination -L * δ * hd1
  unfold performance
  apply le_sSup
  left
  refine ⟨f, fun y => L * min y δ, 0, x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (huber_shape δ).1.smul hL.le
  · intro y
    simpa using (deriv_f y).hasGradientAt
  · intro y w
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos hL]
    exact mul_le_mul_of_nonneg_left ((huber_shape δ).2.2 y w) hL.le
  · intro y
    apply mul_le_mul_of_nonneg_left _ hL.le
    simp only [huber, ite_eq_left hd.le, zero_pow (by decide : 2 ≠ 0), zero_div]
    split
    · positivity
    · next hy => nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hy) hd.le]
  · rw [← sub_pos, gap]
    positivity
  · intro k hk
    have hs : (∑ i ∈ Finset.range k, β i k • (L * min (x i) δ)) =
        (∑ i ∈ Finset.range k, β i k) * (L * δ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [before i ((Finset.mem_range.mp hi).trans_le hk), smul_eq_mul]
    rw [hs, h0, smul_eq_mul]
    unfold x
    rw [mul_sub, hd1]
    field_simp
  · have last : min (x N) δ = δ * min (R + 1 - ∑ i ∈ Finset.range N, β i N) 1 := by
      rw [mul_min_of_nonneg _ _ hd.le, mul_one]
    simp only [last, gap, Real.norm_eq_abs, sq_abs]
    congr 1
    field_simp

/-- Lemma 1. For L > 0 the plateau instance gives a lower bound at each positive horizon. -/
theorem plateau_bound (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool) (N : ℕ) (hN : 0 < N) :
    ENNReal.ofReal (1 / (record β N + 1/2)) ≤ performance β L b N := by
  have hR : 0 ≤ record β N := by simpa using huber_row_le β hN.le
  have h := huber_bound β L hL b N (record β N) hR
    (fun _ hi => huber_row_le β hi.le)
  rw [min_eq_right (by linarith [huber_row_le β (le_refl N)]), one_pow] at h
  exact h

/-- Lemma 2. Threshold crossing for L > 0 at a new record at horizon n+1. -/
theorem crossing_bound (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool) (n : ℕ)
    (h : record β n < record β (n+1)) :
    ENNReal.ofReal ((record β (n+1) - record β n - 1)^2 / (record β n + 1/2)) ≤
      performance β L b (n+1) := by
  have row : record β (n+1) = ∑ i ∈ Finset.range (n+1), β i (n+1) := by
    obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_sup'
      (Finset.nonempty_range_add_one (n := n+1)) (fun k => ∑ i ∈ Finset.range k, β i k)
    have hk' : k ≤ n+1 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rcases hk'.eq_or_lt with rfl | hlt
    · exact he
    · exact False.elim (h.not_ge (he.trans_le (huber_row_le β (Nat.le_of_lt_succ hlt))))
  have hR : 0 ≤ record β n := by simpa using huber_row_le β (Nat.zero_le n)
  have hj := huber_bound β L hL b (n+1) (record β n) hR
    (fun _ hi => huber_row_le β (Nat.le_of_lt_succ hi))
  rw [← row, min_eq_left (by linarith),
    show record β n + 1 - record β (n+1) = -(record β (n+1) - record β n - 1) by ring,
    neg_sq] at hj
  exact hj

end AccelerationGradientNorm
end
