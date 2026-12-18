module

public import AccelerationGradientNorm.Lemmas.Endpoint

public section
noncomputable section
open Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace AccelerationGradientNorm.OG

theorem theta_zero (m : ℕ) : θ m 0 = first m := by sorry

theorem theta_succ (m i : ℕ) : θ m (i+1) = seqT (m-i) := by sorry

theorem parameters (m : ℕ) :
    θ m (m+1) = 1 ∧ θ m 0 = (1+√(1+8*θ m 1^2))/2 ∧
    ∀ i < m, θ m (i+1) = (1+√(1+4*θ m (i+2)^2))/2 := by sorry

private lemma factors (u v : ℝ) (hu : 1 < u) (hv : 0 < v) (h : v^2 = u^2-u) :
    v^2*(2*v-1) = B u v * (u^2*(2*u-1)) ∧
    v^2*(2*v-1)*(1/v^2 - 1/u^2) = B u v + G u v := by sorry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem efficient (m : ℕ) (L : ℝ) (x g : ℕ → E)
    (hx : ∀ k ≤ m+1, x k = x 0 - (1/L) • ∑ i ∈ Finset.range k,
      table (m+1) i k • g i) :
    ∃ y : ℕ → E, y 0 = x 0 ∧ ∀ i ≤ m,
      y (i+1) = x i - (1/L) • g i ∧
      x (i+1) = y (i+1) + B (θ m i) (θ m (i+1)) • (y (i+1)-y i) +
        G (θ m i) (θ m (i+1)) • (y (i+1)-x i) := by sorry

end AccelerationGradientNorm.OG
end
