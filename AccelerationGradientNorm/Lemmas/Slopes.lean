module

public import AccelerationGradientNorm.Lemmas.Rigidity

public section
noncomputable section
open Filter
open scoped ENNReal Topology
namespace AccelerationGradientNorm

theorem slope_bound_proof (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (a : ℝ) (ha : 0 < a)
    (hB : Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 a))
    (hΔ : Tendsto (fun n => record β (n+1) - record β n) atTop (𝓝 a)) :
    let M := max (1/a) ((a-1)^2/a)
    1/2 ≤ M ∧ (M = 1/2 ↔ a = 2) ∧ ENNReal.ofReal M ≤ liminf (scaled β L b) atTop := by
  sorry

theorem zero_slope_proof (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (hB : Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 0)) :
    Tendsto (scaled β L b) atTop (𝓝 ⊤) := by
  sorry

theorem small_record_proof (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (h : ∀ a : ℝ, 2 < a → ∀ᶠ n : ℕ in atTop, record β n / n ≤ a) :
    ENNReal.ofReal (1/2) ≤ liminf (scaled β L b) atTop := by
  sorry

end AccelerationGradientNorm
end
