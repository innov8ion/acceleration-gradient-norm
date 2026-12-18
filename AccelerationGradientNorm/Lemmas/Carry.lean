module

public import AccelerationGradientNorm.Lemmas.Endpoint

public section
noncomputable section
open Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace AccelerationGradientNorm.OG
namespace Carry
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[expose] def seed (m : ℕ) := 1/(2*seqT m^2)
@[expose] def wt (m j : ℕ) := if j = 0 then seed m else weight m j - weight m (j-1)
@[expose] def rows (N : ℕ) := coeff (wt (N-1)) (mult (N-1))
theorem energy (m : ℕ) (x g : ℕ → E) (f : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (hp : ∀ i j, ‖g i-g j‖^2 / 2 ≤ L*(f i-f j-⟪g j,x i-x j⟫))
    (hx : ∀ k ≤ m+1, x k = x 0 - (1/L) • ∑ i ∈ Finset.range k,
      rows (m+1) i k • g i) :
    (2 * seqT m ^ 2 - 1/2) * ‖g (m+1)‖^2 ≤
      L*(f 0-f (m+1)) + (seqT m^2 / 2 - 1/2) * ‖g 0‖^2 := by
  simp only [rows, Nat.add_sub_cancel] at hx
  let D (i : ℕ) := ∑ j ∈ Finset.range (i+1), wt m j • g j
  let P (i : ℕ) := L * f i - ‖g i‖^2/2
  let Y (i : ℕ) := L • x i - g i
  have h0 : D 0 = seed m • g 0 := by simp [D,wt]
  have hd (i : ℕ) (_ : i < m) :
      D (i+1) = D i + (weight m (i+1)-weight m i) • g (i+1) := by
    simp only [D, Finset.sum_range_succ (n := i+1), wt, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
  have hy (i : ℕ) (hi : i ≤ m) : Y i - Y (i+1) = g (i+1) + mult m i • D i := by
    dsimp only [Y, D]
    rw [hx (i+1) (by omega), hx i (by omega), shiftSum]
    simp only [smul_sub, smul_smul, mul_one_div_cancel hL.ne', one_smul]
    abel
  have h := telescope m Y D g P (fun i j => shifted _ _ _ _ _ _ _ (hp i j)) hy hd

  have ht : 0 < seqT m := by linarith [(first_data m).2.2]
  have hd0 : 0 ≤ seed m := by unfold seed; positivity
  have hpt : ⟪g 0,Y (m+1)-Y 0⟫ ≤ P (m+1)-P 0 := shifted _ _ _ _ _ _ _ (hp _ _)
  have ha : weight m 0 - seed m = seed m := by
    simp only [weight, Nat.sub_zero, seed]
    field_simp
    ring
  have hb : seqT m ^ 4 * seed m ^ 2 = 1/4 := by
    unfold seed
    field_simp
    ring
  rw [h0, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_assoc, hb] at h
  have hh : ‖g (m+1)‖^2 ≤ seed m * (P 0 - P (m+1)) + 1/4 * ‖g 0‖^2 := by
    rw [← ha]
    linarith only [h,mul_le_mul_of_nonneg_left hpt hd0]
  dsimp only [P,seed] at hh
  field_simp at hh
  linarith

theorem subadd (a b : ℕ) : seqT (a+b+1) ≤ seqT a + seqT b := by
  induction b with
  | zero =>
    rw [Nat.add_zero,seqT_succ,seqT_zero]
    have h := Real.sq_sqrt (show 0 ≤ 1+4*seqT a^2 by positivity)
    nlinarith [(first_data a).2.2]
  | succ b ih =>
    rw [show a+b.succ+1 = (a+b+1)+1 by omega]
    conv => lhs; rw [seqT_succ]
    conv => rhs; rhs; rw [seqT_succ]
    have h := Real.sq_sqrt (show 0 ≤ 1+4*seqT (a+b+1)^2 by positivity)
    have h' := Real.sq_sqrt (show 0 ≤ 1+4*seqT b^2 by positivity)
    have hv : 2*seqT b ≤ √(1+4*seqT b^2) := by
      nlinarith [Real.sqrt_nonneg (1+4*seqT b^2)]
    have hu : 0 ≤ seqT a := by linarith [(first_data a).2.2]
    have hs := pow_le_pow_left₀ (by linarith [(first_data (a+b+1)).2.2] : 0 ≤ seqT (a+b+1)) ih 2
    nlinarith [mul_le_mul_of_nonneg_left hv hu,Real.sqrt_nonneg (1+4*seqT b^2)]

theorem tmono : Monotone seqT := by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨hu,hv⟩ := t_back (n+1) 0 (by omega)
  simp only [Nat.sub_zero, Nat.add_sub_cancel] at hu hv
  nlinarith

end Carry

end AccelerationGradientNorm.OG
end
