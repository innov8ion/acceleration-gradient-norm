module

public import AccelerationGradientNorm.Lemmas.Embedding
public import AccelerationGradientNorm.Lemmas.Density

public section
noncomputable section
open Filter
open scoped ENNReal Topology
namespace AccelerationGradientNorm

theorem transfer_fixed_bound (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (h : HasEndpoints L C p) (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = r ∧
      limsup (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^p) * performance β L false n)
        (atTop ⊓ Filter.principal S) ≤ ENNReal.ofReal (C * (2:ℝ)^p * ((1+r)/(1-r))^p) := by
  sorry

theorem transfer_one_bound (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (h : HasEndpoints L C p) (ω : ℕ → ℝ) (hm : Monotone ω)
    (hw : ∀ n, 1 ≤ ω n) (ht : Tendsto ω atTop atTop) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = 1 ∧
      ∀ n ∈ S, 0 < n ∧ performance β L false n ≤ ENNReal.ofReal (ω n / (n:ℝ)^p) := by
  sorry

end AccelerationGradientNorm
end
