module

public import AccelerationGradientNorm.Basic
public import AccelerationGradientNorm.Lemmas.Huber
public import AccelerationGradientNorm.Lemmas.Growth

public section
noncomputable section
open Filter Topology
open scoped ENNReal
namespace AccelerationGradientNorm

/-- Theorem 4. This includes the restriction to one dimension. -/
theorem anytime_bound (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool) :
    ENNReal.ofReal (1/2) ≤ limsup (scaled β L b) atTop := by
  sorry

/-- Corollary 5. Either the limsup is infinite or the liminf has the stated
strictly positive lower bound. Only the finite branch uses the real value γ. -/
theorem tradeoff_bound (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool) :
    limsup (scaled β L b) atTop = ⊤ ∨
    (∃ γ : ℝ, 0 ≤ γ ∧ limsup (scaled β L b) atTop = ENNReal.ofReal γ ∧
      0 < 1 / root γ ∧ ENNReal.ofReal (1 / root γ) ≤ liminf (scaled β L b) atTop) := by
  sorry

end AccelerationGradientNorm
end
