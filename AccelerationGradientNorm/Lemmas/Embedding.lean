module

public import AccelerationGradientNorm.Lemmas.Limits

public section
noncomputable section
open Filter
open scoped ENNReal Topology
namespace AccelerationGradientNorm

theorem best_le_selected (β : ℕ → ℕ → ℝ) (L : ℝ) (n j : ℕ) (hj : j ≤ n) :
    bestPerformance β L n ≤ performance β L false j := by
  sorry

theorem embed_epochs (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (h : HasEndpoints L C p) (m : ℕ → ℕ) (hm : ∀ k, 1 ≤ m k ∧ m k ≤ 2^k) :
    ∃ β : ℕ → ℕ → ℝ, ∀ k n : ℕ, 2^k + (m k - 1) ≤ n → n < 2^(k+1) →
      performance β L false n ≤ ENNReal.ofReal (C / ((m k : ℝ) + 1)^p) := by
  sorry

end AccelerationGradientNorm
end
