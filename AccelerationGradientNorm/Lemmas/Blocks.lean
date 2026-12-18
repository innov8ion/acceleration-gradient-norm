module

public import AccelerationGradientNorm.Lemmas.Selector
public import AccelerationGradientNorm.Lemmas.Transfer
public import AccelerationGradientNorm.Lemmas.Endpoint
public import AccelerationGradientNorm.Lemmas.Identities

public section
noncomputable section
open Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace AccelerationGradientNorm.OG

open Schedule

theorem endpoint_rate (L : ℝ) (hL : 0 < L) : Rate table L 4 2 := by sorry

theorem sparse_acceleration_bound (L : ℝ) (hL : 0 < L) :
    (∃ β : ℕ → ℕ → ℝ,
      β = dyadic ∧ (∀ j : ℕ, let n : ℕ := 2^(j+1) - 1;
        performance β L false n ≤ ENNReal.ofReal (16 / ((n:ℝ)+3)^2)) ∧
      liminf (scaled β L false) atTop = 0 ∧ limsup (scaled β L false) atTop = ⊤) ∧
    (⨅ β : ℕ → ℕ → ℝ, liminf (scaled β L false) atTop) = 0 := by sorry

theorem density_spikes (L : ℝ) (hL : 0 < L) (ω : ℕ → ℝ) (hm : Monotone ω)
    (hw : ∀ n, 1 ≤ ω n) (ht : Tendsto ω atTop atTop) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), β = blocks (lengths 4 2 ω) ∧ lowerDensity S = 1 ∧
      (∀ n ∈ S, 0 < n ∧ record β n = record β (n-1) ∧
        performance β L false n ≤ ENNReal.ofReal (ω n / (n:ℝ)^2)) ∧
      (∀ k : ℕ, ENNReal.ofReal (1/2) ≤ performance β L false (2^k)) ∧
      Tendsto (fun k : ℕ => scaled β L false (2^k)) atTop (𝓝 ⊤) := by sorry

/-- Application of Theorem 11(ii) with the finite rate proved in OG. -/
theorem fixed_acceleration (L r : ℝ) (hL : 0 < L) (hr : 0 < r) (hr' : r < 1) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), β = blocks (fun k => ⌈(1-r)/(1+r) * 2^k⌉₊) ∧ lowerDensity S = r ∧
      limsup (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^2) * performance β L false n)
        (atTop ⊓ Filter.principal S) ≤ ENNReal.ofReal (16 * ((1+r)/(1-r))^2) := by sorry

/-- Section 4 for L > 0 with the logarithmic weight and scaled convergence on the good set. -/
theorem logarithmic_restarts_proof (L : ℝ) (hL : 0 < L) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), β = blocks (lengths 4 2 (fun n => 1 + Real.log n)) ∧ lowerDensity S = 1 ∧
      (∀ n ∈ S, 0 < n ∧ record β n = record β (n-1) ∧
        performance β L false n ≤ ENNReal.ofReal ((1 + Real.log n) / (n:ℝ)^2)) ∧
      Tendsto (scaled β L false) (atTop ⊓ Filter.principal S) (𝓝 0) ∧
      (∀ k : ℕ, ENNReal.ofReal (1/2) ≤ performance β L false (2^k)) ∧
      Tendsto (fun k : ℕ => scaled β L false (2^k)) atTop (𝓝 ⊤) := by sorry

theorem best64 (L : ℝ) (hL : 0 < L) :
    ∃ sel : ℕ → ℕ, (∀ n, sel n ≤ n) ∧
      ∀ n : ℕ, 0 < n → bestPerformance dyadic L n ≤ performance dyadic L false (sel n) ∧
        performance dyadic L false (sel n) ≤ ENNReal.ofReal (64 / ((n:ℝ)+1)^2) := by sorry

end AccelerationGradientNorm.OG
end
