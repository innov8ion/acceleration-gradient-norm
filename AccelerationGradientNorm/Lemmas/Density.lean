module

public import AccelerationGradientNorm.Lemmas.Limits

public section
noncomputable section
open Filter
open scoped ENNReal Topology
namespace AccelerationGradientNorm

@[expose] def goodEpochs (m : ℕ → ℕ) : Set ℕ :=
  {n | ∃ k : ℕ, 2^k + (m k - 1) ≤ n ∧ n < 2^(k+1)}

theorem density_fixed (ε : ℝ) (he : 0 < ε) (he' : ε < 1) :
    lowerDensity (goodEpochs (fun k => ⌈ε * (2:ℝ)^k⌉₊)) = (1-ε)/(1+ε) := by
  sorry

theorem density_full (m : ℕ → ℕ) (hm : ∀ k, 1 ≤ m k ∧ m k ≤ 2^k)
    (ht : Tendsto (fun k => (m k : ℝ) / (2:ℝ)^k) atTop (𝓝 0)) (N : ℕ) :
    lowerDensity (goodEpochs m ∩ Set.Ici N) = 1 := by
  sorry

end AccelerationGradientNorm
end
