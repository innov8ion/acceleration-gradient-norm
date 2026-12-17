module

public import AccelerationGradientNorm.Lemmas.Rigidity

public section
noncomputable section
open Filter
open scoped ENNReal Topology
namespace AccelerationGradientNorm

theorem gd_records_proof (h : ℕ → ℝ) (hp : ∀ i, 0 < h i) :
    let β := fun i (_ : ℕ) => h i
    (∀ n, record β n = ∑ i ∈ Finset.range n, h i) ∧
    (∀ n, record β (n+1) - record β n = h n) ∧
    ∀ a : ℝ, Tendsto h atTop (𝓝 a) → Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 a) := by
  sorry

theorem gd_concentration_proof (h : ℕ → ℝ) (hp : ∀ i, 0 < h i) (L : ℝ) (hL : 0 < L)
    (b : Bool) (ho : limsup (scaled (fun i _ => h i) L b) atTop = ENNReal.ofReal (1/2))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (((Finset.range n).filter fun i => ε ≤ |h i - 2|).card : ℝ) / n)
      atTop (𝓝 0) := by
  sorry

theorem heavy_ball_records_proof (β : ℕ → ℕ → ℝ) (α μ : ℝ) (ha : 0 < α) (hm : |μ| < 1)
    (hr : ∀ᶠ n in atTop, ∀ i < n+2, β i (n+2) =
      (if i < n+1 then (1+μ)*β i (n+1) else 0) -
      (if i < n then μ*β i n else 0) + (if i = n+1 then α else 0)) :
    (∀ᶠ n in atTop, record β n = ∑ i ∈ Finset.range n, β i n) ∧
    Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 (α/(1-μ))) ∧
    Tendsto (fun n => record β (n+1) - record β n) atTop (𝓝 (α/(1-μ))) := by
  sorry

end AccelerationGradientNorm
end
