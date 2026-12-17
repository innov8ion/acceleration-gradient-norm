module

public import AccelerationGradientNorm.Lemmas.Smooth

public section
noncomputable section
open Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace AccelerationGradientNorm

theorem rgp_steps_bound :
    (∀ k : ℕ, 1 < rgpStep (k+1) ∧ rgpStep (k+1) < 2) ∧
    (∀ N : ℕ, 1 / (2 - rgpStep N) = 1/2 + ∑ i ∈ Finset.range N, rgpStep (i+1)) ∧
    Tendsto rgpStep atTop (𝓝 2) := by
  sorry

theorem rgp_exact_bound (L : ℝ) (hL : 0 < L) (b : Bool) (N : ℕ) (hN : 0 < N) :
    performance rgpTable L b N = ENNReal.ofReal (2 - rgpStep N) := by
  sorry

theorem rgp_quadratic_bound (L : ℝ) (hL : 0 < L) (b : Bool) :
    let f : ℝ → ℝ := fun y => L * y^2 / 2
    let g : ℝ → ℝ := fun y => L * y
    ConvexOn ℝ Set.univ f ∧ (∀ y, HasGradientAt f (g y) y) ∧
    (∀ y w, ‖g y - g w‖ ≤ L * ‖y - w‖) ∧ (∀ y, f 0 ≤ f y) ∧ f 0 < f 1 ∧
    ∃ x : ℕ → ℝ, x 0 = 1 ∧
      (∀ k, x k = x 0 - (1 / L) • ∑ i ∈ Finset.range k, rgpTable i k • g (x i)) ∧
      ∀ N : ℕ, 0 < N → performance rgpTable L b N =
        ENNReal.ofReal (‖g (x N)‖^2 / (L * (f (x 0) - f 0))) := by
  sorry

theorem rgp_attainment_bound (L : ℝ) (hL : 0 < L) (b : Bool) :
    Tendsto (scaled rgpTable L b) atTop (𝓝 (ENNReal.ofReal (1/2))) ∧
    (⨅ β : ℕ → ℕ → ℝ, limsup (scaled β L b) atTop) = ENNReal.ofReal (1/2) := by
  sorry

end AccelerationGradientNorm
end
