module

public import AccelerationGradientNorm.Lemmas.Smooth

public section
noncomputable section
open Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace AccelerationGradientNorm

namespace FiniteRun

-- Row i+1 uses the current gradient and a weighted sum through i, inclusive.
private def coeff (w c : ℕ → ℝ) (j n : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => ℝ) 0 (fun i b => if j ≤ i then b + (if j = i then 1 else 0) + c i * w j else 0) n

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem shiftSum (w c : ℕ → ℝ) (g : ℕ → E) (k : ℕ) :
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

private theorem shifted (x y g h : E) (L a b : ℝ)
    (h1 : ‖g-h‖^2 / 2 ≤ L*(a-b-⟪h,x-y⟫)) :
    ⟪h, (L • x - g) - (L • y - h)⟫ ≤ (L*a-‖g‖^2/2)-(L*b-‖h‖^2/2) := by
  rw [norm_sub_sq_real, inner_sub_right, real_inner_comm h g] at h1
  simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith

-- Index this sequence by the number of remaining steps minus one.
private def seqT : ℕ → ℝ
  | 0 => 1
  | n+1 => (1 + Real.sqrt (1 + 4 * seqT n ^ 2)) / 2

private theorem t_lower (n : ℕ) : ((n:ℝ)+2)/2 ≤ seqT n := by
  induction n with
  | zero => norm_num [seqT]
  | succ n ih =>
    rw [seqT, Nat.cast_succ]
    have h := Real.sq_sqrt (show 0 ≤ 1 + 4 * seqT n ^2 by positivity)
    have hn := Real.sqrt_nonneg (1 + 4 * seqT n ^2)
    have hle : 2 * seqT n ≤ Real.sqrt (1 + 4 * seqT n ^2) := by nlinarith
    linarith

private theorem t_back (m i : ℕ) (hi : i < m) :
    1 < seqT (m-i) ∧ seqT (m-(i+1))^2 = seqT (m-i)^2 - seqT (m-i) := by
  constructor
  · have hn : (1:ℝ) ≤ ((m-i:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ m-i by omega)
    linarith [t_lower (m-i)]
  · rw [show m-i = (m-(i+1)) + 1 by omega, seqT]
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + 4 * seqT (m-(i+1)) ^2 by positivity)]

private def weight (m i : ℕ) : ℝ := 1 / seqT (m-i)^2
private def mult (m i : ℕ) : ℝ := seqT (m-i)^2 * (2 * seqT (m-i)-1)

-- The potential W pays for one more gradient at the terminal step.
private theorem telescope (m : ℕ) (Y D g : ℕ → E) (P : ℕ → ℝ)
    (hp : ∀ i j, ⟪g j,Y i-Y j⟫ ≤ P i-P j)
    (hy : ∀ i ≤ m, Y i-Y (i+1) = g (i+1)+mult m i • D i)
    (hd0 : D 0 = 0)
    (hd : ∀ i < m, D (i+1) = D i + (weight m (i+1)-weight m i) • g (i+1)) :
    ‖g (m+1)‖^2 ≤ weight m 0 * (P 0 - P (m+1)) := by
  let W (i : ℕ) := weight m i * (P i-P (m+1)) +
    ⟪D i,Y (m+1)-Y i⟫ + seqT (m-i)^4*‖D i‖^2
  have hstep (i : ℕ) (hi : i < m) : W (i+1) ≤ W i := by
    obtain ⟨hu,hv⟩ := t_back m i hi
    obtain ⟨hd',h₁,h₂,h₃⟩ := scalar _ _ hu hv
    have h := drift _ _ _ _ _ _ _ _ _ _ _ _ _
      (by unfold weight; positivity : 0 ≤ weight m i)
      hd' h₁ h₂ h₃ (hy i hi.le) (hp i (i+1)) (hp (m+1) (i+1))
    dsimp [W]
    rw [hd i hi]
    unfold weight at *
    rw [add_sub_cancel, ← pow_mul] at h
    exact h
  have hmono (i : ℕ) (hi : i ≤ m) : W i ≤ W 0 := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (hstep i hi).trans (ih (by omega))
  have hend : ‖g (m+1)‖^2 ≤ W m := by
    have h := hy m le_rfl
    simp only [mult, Nat.sub_self, seqT, one_pow, mul_one, show (2:ℝ)-1 = 1 by norm_num,
      one_smul] at h
    simpa [W, weight, seqT] using finalstep _ _ _ _ _ _ h (hp m (m+1))
  simpa [W,hd0] using hend.trans (hmono m le_rfl)

private def delta (m j : ℕ) : ℝ := weight m j - weight m (j-1)

private theorem trajectory (m : ℕ) (x g : ℕ → E) (f : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (hp : ∀ i j, ‖g i-g j‖^2 / 2 ≤ L*(f i-f j-⟪g j,x i-x j⟫))
    (hx : ∀ k ≤ m+1, x k = x 0 - (1/L) • ∑ i ∈ Finset.range k,
      coeff (delta m) (mult m) i k • g i)
    (fmin : ℝ) (hgap : ‖g (m+1)‖^2 / 2 ≤ L*(f (m+1)-fmin))
    (hpos : fmin < f 0) :
    ‖g (m+1)‖^2 / (L*(f 0 - fmin)) ≤ 4 / ((m:ℝ) + 1 + 1)^2 := by
  let D (i : ℕ) := ∑ j ∈ Finset.range (i+1), delta m j • g j
  let P (i : ℕ) := L * f i - ‖g i‖^2/2
  let Y (i : ℕ) := L • x i - g i
  have h0 : D 0 = 0 := by simp [D,delta]
  have hd (i : ℕ) (_ : i < m) :
      D (i+1) = D i + (weight m (i+1)-weight m i) • g (i+1) := by
    simp only [D, Finset.sum_range_succ (n := i+1), delta, Nat.add_sub_cancel]
  have hy (i : ℕ) (hi : i ≤ m) : Y i - Y (i+1) = g (i+1) + mult m i • D i := by
    dsimp only [Y, D]
    rw [hx (i+1) (by omega), hx i (by omega), shiftSum]
    simp only [smul_sub, smul_smul, mul_one_div_cancel hL.ne', one_smul]
    abel
  have h := telescope m Y D g P (fun i j => shifted _ _ _ _ _ _ _ (hp i j)) hy h0 hd
  have hgap0 : 0 < L*(f 0 - fmin) := mul_pos hL (sub_pos.mpr hpos)
  have hP : P 0 - P (m+1) ≤ L*(f 0-fmin) := by
    dsimp only [P]
    linarith [sq_nonneg ‖g 0‖]
  have hw : weight m 0 ≤ 4 / ((m:ℝ) + 1 + 1)^2 := by
    unfold weight
    rw [Nat.sub_zero]
    have hm := t_lower m
    have ht : 0 < seqT m := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  apply (div_le_iff₀ hgap0).mpr
  exact h.trans ((mul_le_mul_of_nonneg_left hP (by unfold weight; positivity)).trans
    (mul_le_mul_of_nonneg_right hw hgap0.le))

private theorem ratio [CompleteSpace E] (m : ℕ) (L : ℝ) (hL : 0 < L)
    {r : ℝ≥0∞} (hr : realizes E (coeff (delta m) (mult m)) L (m+1) r) :
    r ≤ ENNReal.ofReal (4 / (((m+1:ℕ) : ℝ)+1)^(2:ℝ)) := by
  obtain ⟨f,g,z,x,hc,hd,hl,hz,hpos,hx,rfl⟩ := hr
  rw [Real.rpow_two, Nat.cast_add, Nat.cast_one]
  apply ENNReal.ofReal_le_ofReal
  exact trajectory m x (fun i => g (x i)) (fun i => f (x i)) L hL
    (fun i j => smooth_interpolation hL hc hd hl (x i) (x j)) hx (f z)
    (smooth_gap hL hd hl hz _) hpos

end FiniteRun

theorem finite_acceleration_bound (L : ℝ) (hL : 0 < L) : HasEndpoints L 4 2 := by
  rintro (_ | m) hm
  · omega
  refine ⟨FiniteRun.coeff (FiniteRun.delta m) (FiniteRun.mult m), sSup_le ?_⟩
  rintro r (hr | ⟨_, d, _, hr⟩)
  · exact FiniteRun.ratio m L hL hr
  · exact FiniteRun.ratio m L hL hr

end AccelerationGradientNorm
end
