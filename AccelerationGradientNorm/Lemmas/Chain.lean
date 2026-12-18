module

public import AccelerationGradientNorm.Lemmas.Endpoint

public section
noncomputable section
open Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace AccelerationGradientNorm.OG

open Nat (fib)
@[expose] def start (j : ℕ) := fib (j+2) - 1
theorem next (j : ℕ) : start (j+1) = start j + fib (j+1) := by sorry

theorem inc : StrictMono start := by sorry

theorem cover (n : ℕ) : ∃ j, start j ≤ n ∧ n < start (j+1) := by sorry

@[expose] def block (i : ℕ) := (cover i).choose
theorem loc (i : ℕ) : start (block i) ≤ i ∧ i < start (block i + 1) := by sorry

@[expose] def assemble (A : ℕ → ℕ → ℕ → ℝ) (i n : ℕ) : ℝ :=
  let k := block i
  A (fib (k+1)) (i-start k) (min (n-start k) (fib (k+1)))

theorem local_run (A : ℕ → ℕ → ℕ → ℝ) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (x g : ℕ → E) (N : ℕ)
    (hx : ∀ n ≤ N, x n = x 0 - (1/L) • ∑ i ∈ Finset.range n, assemble A i n • g i)
    (j : ℕ) (hj : start (j+1) ≤ N) (t : ℕ) (ht : t ≤ fib (j+1)) :
    x (start j + t) = x (start j + 0) - (1/L) • ∑ i ∈ Finset.range t,
      A (fib (j+1)) i t • g (start j+i) := by sorry

@[expose] def chain := assemble table

theorem fibBound (j : ℕ) (hj : 0 < j) : 8*fib (j+1) ≤ 13*fib j + 4 := by sorry

private lemma numerical (a b : ℝ) (ha : 1 ≤ a) (hb : a ≤ b) (h : 8*b ≤ 13*a+4) :
    4 * (a+2*b-1)^2 ≤ 45*a*b := by sorry

theorem budget (n j : ℕ) (hn : 0 < n) (_hl : start j ≤ n) (hu : n < start (j+1)) :
    4 * ((n:ℝ)+1)^2 ≤ 45*(fib j:ℝ)*(fib (j+1):ℝ) := by sorry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem spent (L : ℝ) (hL : 0 < L) (x g : ℕ → E) (f : ℕ → ℝ) (N : ℕ)
    (hp : ∀ i j, ‖g i-g j‖^2 / 2 ≤ L*(f i-f j-⟪g j,x i-x j⟫))
    (hx : ∀ n ≤ N, x n = x 0 - (1/L) • ∑ i ∈ Finset.range n, chain i n • g i)
    (d : ℝ) (hd : ∀ i ≤ N, d ≤ ‖g i‖^2) (j : ℕ) (hj : start j ≤ N) :
    (fib j:ℝ) * fib (j+1) * d ≤ 4 * (L*(f 0 - f (start j))) := by sorry

private theorem best_run [CompleteSpace E] (L : ℝ) (hL : 0 < L) (N : ℕ) (hn : 0 < N)
    {r : ℝ≥0∞} (hr : realizesBest E chain L N r) :
    r ≤ ENNReal.ofReal (45 / ((N:ℝ)+1)^2) := by sorry

theorem best45 (L : ℝ) (hL : 0 < L) (N : ℕ) (hn : 0 < N) :
    bestPerformance chain L N ≤ ENNReal.ofReal (45 / ((N:ℝ)+1)^2) := by sorry

end AccelerationGradientNorm.OG
end
