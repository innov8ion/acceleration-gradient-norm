module

public import AccelerationGradientNorm.Lemmas.Selector
public import AccelerationGradientNorm.Lemmas.Transfer
public import AccelerationGradientNorm.Lemmas.Endpoint

public section
noncomputable section
open Filter
open scoped ENNReal Topology
namespace AccelerationGradientNorm

theorem density_one_bound (L : ℝ) (hL : 0 < L) (ω : ℕ → ℝ) (hm : Monotone ω)
    (hw : ∀ n, 1 ≤ ω n) (ht : Tendsto ω atTop atTop) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = 1 ∧
      ∀ n ∈ S, 0 < n ∧ performance β L false n ≤ ENNReal.ofReal (ω n / (n:ℝ)^2) := by
  sorry

theorem best_so_far_bound (L : ℝ) (hL : 0 < L) :
    ∃ (β : ℕ → ℕ → ℝ) (sel : ℕ → ℕ), (∀ n, sel n ≤ n) ∧
      ∀ n : ℕ, 0 < n → bestPerformance β L n ≤ performance β L false (sel n) ∧
        performance β L false (sel n) ≤ ENNReal.ofReal (64 / ((n:ℝ)+1)^2) := by
  sorry

theorem sparse_acceleration_bound (L : ℝ) (hL : 0 < L) :
    (∃ β : ℕ → ℕ → ℝ,
      (∀ j : ℕ, let n : ℕ := 2^(j+1) - 1;
        performance β L false n ≤ ENNReal.ofReal (16 / ((n:ℝ)+3)^2)) ∧
      liminf (scaled β L false) atTop = 0 ∧ limsup (scaled β L false) atTop = ⊤) ∧
    (⨅ β : ℕ → ℕ → ℝ, liminf (scaled β L false) atTop) = 0 := by
  sorry

end AccelerationGradientNorm
end
