module

public import AccelerationGradientNorm.Lemmas.Limits

public section
noncomputable section
open Filter
open scoped ENNReal Topology
namespace AccelerationGradientNorm

theorem regular_growth_bound (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (a : ℝ) (ha : 0 ≤ a)
    (hB : Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 a))
    (hΔ : Tendsto (fun n => record β (n+1) - record β n) atTop (𝓝 a)) :
    ENNReal.ofReal (1/2) ≤ liminf (scaled β L b) atTop := by
  sorry

theorem optimal_convergence_bound (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (h : limsup (scaled β L b) atTop = ENNReal.ofReal (1/2)) :
    Tendsto (scaled β L b) atTop (𝓝 (ENNReal.ofReal (1/2))) := by
  sorry

theorem rigidity_bound (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (h : limsup (scaled β L b) atTop = ENNReal.ofReal (1/2)) :
    Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 2) ∧
    Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range n, |record β (k+1) - record β k - 2|) / n) atTop (𝓝 0) := by
  sorry

end AccelerationGradientNorm
end
