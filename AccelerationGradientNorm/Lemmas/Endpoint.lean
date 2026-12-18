module

public import AccelerationGradientNorm.Lemmas.Smooth

public section
noncomputable section
open Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace AccelerationGradientNorm

namespace OG

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem shiftSum (w c : ℕ → ℝ) (g : ℕ → E) (k : ℕ) :
    ∑ j ∈ Finset.range (k+1), coeff w c j (k+1) • g j =
      (∑ j ∈ Finset.range k, coeff w c j k • g j) + g k +
        c k • ∑ j ∈ Finset.range (k+1), w j • g j := by
  have h : ∀ i ≤ k, coeff w c k i = 0 := by
    intro i
    induction i with
    | zero => intro; rfl
    | succ i ih =>
      intro hi
      change (if k ≤ i then coeff w c k i + (if k = i then (1:ℝ) else 0) + c i * w k else 0) = 0
      rw [ite_eq_right (by omega)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j => w j • g j)]
  have e (j : ℕ) (hj : j ≤ k) : coeff w c j (k+1) =
      coeff w c j k + (if j = k then (1:ℝ) else 0) + c k * w j := by
    change (if j ≤ k then coeff w c j k + (if j = k then (1:ℝ) else 0) + c k * w j else 0) = _
    simp only [hj, ite_true]
  rw [Finset.sum_congr (s₂ := Finset.range k) (g := fun j => (coeff w c j k + c k * w j) • g j)
    rfl (by intro j hj; rw [e j (Finset.mem_range.mp hj).le, ite_eq_right (Finset.mem_range.mp hj).ne, add_zero])]
  simp only [e k le_rfl, h k le_rfl, ite_true, zero_add, add_smul, mul_smul, one_smul,
    Finset.sum_add_distrib, smul_add, Finset.smul_sum]
  abel

private theorem scalar (u v : ℝ) (hu : 1 < u) (hv : v = u^2 - u) :
    let a := 1 / u^2
    let d := 1 / v - a
    let c := u^2 * (2*u-1)
    0 ≤ d ∧ v^2*d^2 = a ∧ 2*v^2*d = a*c-1 ∧ u^4-v^2=c := by
  dsimp only
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by nlinarith
  refine ⟨sub_nonneg.mpr (one_div_le_one_div_of_le hv0 (by linarith)), ?_, ?_, ?_⟩
  all_goals field_simp; rw [hv]; ring

private theorem drift (Y Z T D g : E) (P R Q a d q v c : ℝ)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (h₁ : v*d^2 = a)
    (h₂ : 2*v*d = a*c-1) (h₃ : q-v=c)
    (hy : Y-Z = g+c • D)
    (hp : ⟪g,Y-Z⟫ ≤ P-R) (hr : ⟪g,T-Z⟫ ≤ Q-R) :
    (a+d)*(R-Q) + ⟪D+d • g,T-Z⟫ + v*‖D+d • g‖^2 ≤
    a*(P-Q) + ⟪D,T-Y⟫ + q*‖D‖^2 := by
  rw [hy, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm D g] at hp
  have e : T-Y = T-Z - (g+c • D) := by rw [← hy]; abel
  rw [e, inner_sub_right D (T-Z) (g+c • D), inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, inner_add_left, real_inner_smul_left, norm_add_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linarith only [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hr hd,
    congrArg (fun x : ℝ => x * ‖g‖^2) h₁, congrArg (fun x : ℝ => x * ⟪D,g⟫) h₂,
    congrArg (fun x : ℝ => x * ‖D‖^2) h₃]

private theorem finalstep (Y T D g : E) (P Q : ℝ) (hy : Y-T = g+D)
    (hp : ⟪g,Y-T⟫ ≤ P-Q) :
    ‖g‖^2 ≤ 1*(P-Q)+⟪D,T-Y⟫+1*‖D‖^2 := by
  rw [hy, inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm D g] at hp
  rw [← neg_sub Y T, hy, inner_neg_right, inner_add_right, real_inner_self_eq_norm_sq]
  linarith

theorem shifted (x y g h : E) (L a b : ℝ)
    (h1 : ‖g-h‖^2 / 2 ≤ L*(a-b-⟪h,x-y⟫)) :
    ⟪h, (L • x - g) - (L • y - h)⟫ ≤ (L*a-‖g‖^2/2)-(L*b-‖h‖^2/2) := by
  rw [norm_sub_sq_real, inner_sub_right, real_inner_comm h g] at h1
  simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith

theorem seqT_zero : seqT 0 = 1 := by sorry

theorem seqT_succ (n : ℕ) : seqT (n+1) = (1 + Real.sqrt (1+4*seqT n^2))/2 := by sorry

theorem t_lower (n : ℕ) : ((n:ℝ)+2)/2 ≤ seqT n := by sorry

theorem t_back (m i : ℕ) (hi : i < m) :
    1 < seqT (m-i) ∧ seqT (m-(i+1))^2 = seqT (m-i)^2 - seqT (m-i) := by sorry

-- The potential W pays for one more gradient at the terminal step.
theorem telescope (m : ℕ) (Y D g : ℕ → E) (P : ℕ → ℝ)
    (hp : ∀ i j, ⟪g j,Y i-Y j⟫ ≤ P i-P j)
    (hy : ∀ i ≤ m, Y i-Y (i+1) = g (i+1)+mult m i • D i)

    (hd : ∀ i < m, D (i+1) = D i + (weight m (i+1)-weight m i) • g (i+1)) :
    ‖g (m+1)‖^2 ≤ weight m 0 * (P 0 - P (m+1)) +
      ⟪D 0,Y (m+1)-Y 0⟫ + seqT m ^4 * ‖D 0‖^2 := by sorry

theorem first_data (m : ℕ) :
    1 < first m ∧ first m ^ 2 - first m = 2 * seqT m ^ 2 ∧ 1 ≤ seqT m := by sorry

theorem energy (m : ℕ) (x g : ℕ → E) (f : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (hp : ∀ i j, ‖g i-g j‖^2 / 2 ≤ L*(f i-f j-⟪g j,x i-x j⟫))
    (hx : ∀ k ≤ m+1, x k = x 0 - (1/L) • ∑ i ∈ Finset.range k,
      table (m+1) i k • g i) :
    first m ^ 2 * ‖g (m+1)‖^2 ≤ 2 * (L*(f 0-f (m+1))+‖g (m+1)‖^2/2) := by sorry

theorem credit (m : ℕ) : ((m:ℝ)+2)^2 ≤ 2 * (first m ^ 2 - 1) := by sorry

theorem exact_upper (m : ℕ) (L : ℝ) (hL : 0 < L) :
    performance (table (m+1)) L false (m+1) ≤ ENNReal.ofReal (2 / first m ^ 2) := by sorry

theorem bound (L : ℝ) (hL : 0 < L) (n : ℕ) (hn : 1 ≤ n) :
    performance (table n) L false n ≤ ENNReal.ofReal (4 / ((n:ℝ)+1)^(2:ℝ)) := by sorry

end OG

theorem finite_acceleration_bound (L : ℝ) (hL : 0 < L) : HasEndpoints L 4 2 := by sorry

end AccelerationGradientNorm
end
