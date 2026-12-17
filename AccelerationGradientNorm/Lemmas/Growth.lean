module

public import AccelerationGradientNorm.Basic

public section
noncomputable section
open Filter Topology
open scoped ENNReal
namespace AccelerationGradientNorm

/-- Lemma 8. The limsup upper bound in its eventual form for every strict majorant. -/
theorem scalar_growth_bound (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) (hm : Monotone B)
    (γ : ℝ) (hγ : 0 < γ)
    (h : ∀ᶠ n in atTop, B (n+1) - B n ≤ 1 + Real.sqrt (γ * (B n + 1/2) / (n+1 : ℝ))) :
    ∀ a : ℝ, root γ < a → ∀ᶠ n : ℕ in atTop, (B n + 1/2) / n ≤ a := by
  sorry

end AccelerationGradientNorm
end
