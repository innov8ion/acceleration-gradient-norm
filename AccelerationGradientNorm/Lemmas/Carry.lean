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
      L*(f 0-f (m+1)) + (seqT m^2 / 2 - 1/2) * ‖g 0‖^2 := by sorry

theorem subadd (a b : ℕ) : seqT (a+b+1) ≤ seqT a + seqT b := by sorry

theorem tmono : Monotone seqT := by sorry

end Carry

end AccelerationGradientNorm.OG
end
