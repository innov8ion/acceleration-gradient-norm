module

public import AccelerationGradientNorm.Lemmas.Chain
public import AccelerationGradientNorm.Lemmas.Carry
public import AccelerationGradientNorm.Lemmas.Embedding

public section
noncomputable section
open Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace AccelerationGradientNorm.OG

namespace Carry
open Nat (fib)

@[expose] def chain := assemble rows

theorem window (j : ℕ) (hj : 0 < j) :
    55*fib (j+1) ≤ 89*fib j + 27 := by sorry

@[expose] def scale (j : ℕ) := seqT (fib j - 1)

theorem doubling (j : ℕ) (hj : 0 < j) : scale (j+1) ≤ 2 * scale j := by sorry

theorem cap (N j : ℕ) (hj : 0 < j) (hu : N < start (j+1)) :
    ((N:ℝ)+1)^2 ≤ 36*(2*scale j^2) := by sorry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem accumulated (L : ℝ) (hL : 0 < L) (x g : ℕ → E) (f : ℕ → ℝ) (N : ℕ)
    (hp : ∀ i j, ‖g i-g j‖^2 / 2 ≤ L*(f i-f j-⟪g j,x i-x j⟫))
    (hx : ∀ n ≤ N, x n = x 0 - (1/L) • ∑ i ∈ Finset.range n, chain i n • g i)
    (j : ℕ) (hj : start j ≤ N) :
    (if j = 0 then 0 else 2*scale j^2 - 1/2) * ‖g (start j)‖^2 ≤
      L*(f 0 - f (start j)) := by sorry

private theorem selected_run [CompleteSpace E] (L : ℝ) (hL : 0 < L)
    (N j : ℕ) (hj : 0 < j) (hu : N < start (j+1)) {r : ℝ≥0∞}
    (hr : realizes E chain L (start j) r) :
    r ≤ ENNReal.ofReal (36 / ((N:ℝ)+1)^2) := by sorry

@[expose] def selector (N : ℕ) := start (block N)

theorem selected36 (L : ℝ) (hL : 0 < L) :
    (∀ N, selector N ≤ N) ∧ ∀ N : ℕ, 0 < N →
    bestPerformance chain L N ≤ performance chain L false (selector N) ∧
    performance chain L false (selector N) ≤ ENNReal.ofReal (36 / ((N:ℝ)+1)^2) := by sorry

end Carry

end AccelerationGradientNorm.OG
end
