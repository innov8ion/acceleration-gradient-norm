module

public import AccelerationGradientNorm.Basic

public section
noncomputable section
open Filter Topology
open scoped ENNReal
namespace AccelerationGradientNorm

/-- Lemma 1. The plateau instance bounds performance at every positive horizon. -/
theorem plateau_bound (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool) (N : ℕ) (hN : 0 < N) :
    ENNReal.ofReal (1 / (record β N + 1/2)) ≤ performance β L b N := by
  sorry

/-- Lemma 2. The new record occurs at horizon n+1. -/
theorem crossing_bound (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool) (n : ℕ)
    (h : record β n < record β (n+1)) :
    ENNReal.ofReal ((record β (n+1) - record β n - 1)^2 / (record β n + 1/2)) ≤
      performance β L b (n+1) := by
  sorry

end AccelerationGradientNorm
end
