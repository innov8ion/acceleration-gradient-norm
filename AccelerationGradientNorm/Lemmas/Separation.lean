module

public import AccelerationGradientNorm.Lemmas.Delay
public import AccelerationGradientNorm.Lemmas.Regular

public section
noncomputable section
open Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace AccelerationGradientNorm.OG

theorem separate (L : ℝ) (hL : 0 < L) (b : Bool) :
    (¬ ∀ β, Regular β → FiniteCap β L b) ∧
    (¬ ∀ β, FiniteCap β L b → Regular β) ∧
    (∃ β, ¬ Regular β ∧ limsup (scaled β L b) atTop = ENNReal.ofReal (1/2) ∧
      liminf (scaled β L b) atTop = ENNReal.ofReal (1/2)) ∧
    (∃ β, Regular β ∧ limsup (scaled β L b) atTop = ENNReal.ofReal 1 ∧
      ENNReal.ofReal (1 / root 1) < ENNReal.ofReal (1/2) ∧
      ENNReal.ofReal (1/2) ≤ liminf (scaled β L b) atTop) := by sorry

end AccelerationGradientNorm.OG
end
