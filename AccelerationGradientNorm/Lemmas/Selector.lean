module

public import AccelerationGradientNorm.Lemmas.Embedding

public section
noncomputable section
open Filter
open scoped ENNReal Topology
namespace AccelerationGradientNorm

namespace Schedule

theorem explicit_best (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (A₀ : ℕ → ℕ → ℕ → ℝ) (h : Rate A₀ L C p) :
    ∃ (β : ℕ → ℕ → ℝ) (sel : ℕ → ℕ), β = rows A₀ (fun k => 2^k) ∧ (∀ n, sel n ≤ n) ∧
      ∀ n : ℕ, 0 < n → bestPerformance β L n ≤ performance β L false (sel n) ∧
        performance β L false (sel n) ≤ ENNReal.ofReal (C * (4:ℝ)^p / ((n:ℝ)+1)^p) := by sorry

end Schedule

theorem transfer_best_bound (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (h : HasEndpoints L C p) :
    ∃ (β : ℕ → ℕ → ℝ) (sel : ℕ → ℕ), (∀ n, sel n ≤ n) ∧
      ∀ n : ℕ, 0 < n → bestPerformance β L n ≤ performance β L false (sel n) ∧
        performance β L false (sel n) ≤ ENNReal.ofReal (C * (4:ℝ)^p / ((n:ℝ)+1)^p) := by sorry

end AccelerationGradientNorm
end
