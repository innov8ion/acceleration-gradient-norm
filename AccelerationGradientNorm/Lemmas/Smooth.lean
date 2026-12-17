module

public import AccelerationGradientNorm.Lemmas.Limits

public section
noncomputable section
open Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace AccelerationGradientNorm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {g : E → E} {L : ℝ}

theorem smooth_interpolation (hL : 0 < L) (hc : ConvexOn ℝ Set.univ f)
    (hd : ∀ y, HasGradientAt f (g y) y)
    (hl : ∀ x y, ‖g x - g y‖ ≤ L * ‖x-y‖) (x y : E) :
    ‖g x - g y‖^2 / 2 ≤ L * (f x - f y - ⟪g y, x-y⟫) := by
  sorry

theorem smooth_gap (hL : 0 < L) (hd : ∀ y, HasGradientAt f (g y) y)
    (hl : ∀ x y, ‖g x - g y‖ ≤ L * ‖x-y‖) {z : E} (hz : ∀ y, f z ≤ f y) (x : E) :
    ‖g x‖^2 / 2 ≤ L * (f x - f z) := by
  sorry

end AccelerationGradientNorm
end
