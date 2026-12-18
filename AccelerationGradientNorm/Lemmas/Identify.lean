module

public import AccelerationGradientNorm.Lemmas.Endpoint

public section
noncomputable section
open Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace AccelerationGradientNorm.OG

theorem theta_zero (m : ℕ) : θ m 0 = first m := rfl

theorem theta_succ (m i : ℕ) : θ m (i+1) = seqT (m-i) := by simp [θ]

theorem parameters (m : ℕ) :
    θ m (m+1) = 1 ∧ θ m 0 = (1+√(1+8*θ m 1^2))/2 ∧
    ∀ i < m, θ m (i+1) = (1+√(1+4*θ m (i+2)^2))/2 := by
  refine ⟨by simp [theta_succ,seqT_zero],by simp [theta_succ,theta_zero,first],?_⟩
  intro i hi
  simp only [theta_succ, show m-i = m-(i+1)+1 by omega]
  rw [seqT_succ]

private lemma factors (u v : ℝ) (hu : 1 < u) (hv : 0 < v) (h : v^2 = u^2-u) :
    v^2*(2*v-1) = B u v * (u^2*(2*u-1)) ∧
    v^2*(2*v-1)*(1/v^2 - 1/u^2) = B u v + G u v := by
  have h0 : 0 < u := by linarith
  have h1 : 0 < 2*u-1 := by linarith
  unfold B G
  constructor
  · field_simp
    rw [h]
    ring
  · calc
      _ = (2*v-1)*(u^2-v^2)/u^2 := by field_simp
      _ = _ := by rw [h]; field_simp; ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem efficient (m : ℕ) (L : ℝ) (x g : ℕ → E)
    (hx : ∀ k ≤ m+1, x k = x 0 - (1/L) • ∑ i ∈ Finset.range k,
      table (m+1) i k • g i) :
    ∃ y : ℕ → E, y 0 = x 0 ∧ ∀ i ≤ m,
      y (i+1) = x i - (1/L) • g i ∧
      x (i+1) = y (i+1) + B (θ m i) (θ m (i+1)) • (y (i+1)-y i) +
        G (θ m i) (θ m (i+1)) • (y (i+1)-x i) := by
  simp only [table,Nat.add_sub_cancel] at hx
  let D (i : ℕ) := ∑ j ∈ Finset.range (i+1), delta m j • g j
  let Z (i : ℕ) := mult m i • D i
  let y : ℕ → E := fun n => if n = 0 then x 0 else x (n-1) - (1/L) • g (n-1)
  have hy (i : ℕ) : y (i+1) = x i - (1/L) • g i := by simp [y]
  have hz (i : ℕ) (hi : i ≤ m) : x (i+1) = y (i+1) - (1/L) • Z i := by
    rw [hy,hx (i+1) (by omega), hx i (by omega), shiftSum]
    simp only [Z,D,smul_add]
    abel
  refine ⟨y, by simp [y], fun i hi => ⟨hy i, ?_⟩⟩
  rw [hz i hi, hy i]
  cases i with
  | zero =>
    have h : mult m 0 * delta m 0 =
        B (θ m 0) (θ m 1) + G (θ m 0) (θ m 1) := by
      obtain ⟨hu,_,ht⟩ := first_data m
      have hu0 : 0 < first m := by linarith
      have h1 : 0 < 2*first m-1 := by linarith
      have ht0 : 0 < seqT m := by linarith
      simp only [mult,delta,ite_true,theta_zero,theta_succ,Nat.sub_zero,init,B,G]
      field_simp
      ring
    have e : Z 0 = (mult m 0 * delta m 0) • g 0 := by simp [Z,D,mul_smul]
    rw [e,h,show y 0 = x 0 by simp [y]]
    module
  | succ i =>
    obtain ⟨hu,hv⟩ := t_back m i hi
    obtain ⟨hc,hd⟩ := factors _ _ hu (by linarith [(first_data (m-(i+1))).2.2]) hv
    have e : Z (i+1) = B (θ m (i+1)) (θ m (i+2)) • Z i +
        (B (θ m (i+1)) (θ m (i+2)) + G (θ m (i+1)) (θ m (i+2))) • g (i+1) := by
      simp only [Z,D,Finset.sum_range_succ (n := i+1),smul_add,← mul_smul]
      simp only [delta, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, mult, weight, theta_succ]
      rw [hd,hc]
    rw [e,hz i (by omega)]
    module

end AccelerationGradientNorm.OG
end
