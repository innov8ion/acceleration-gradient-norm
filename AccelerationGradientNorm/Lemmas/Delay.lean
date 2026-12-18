module

public import AccelerationGradientNorm.Lemmas.Identities
public import AccelerationGradientNorm.Lemmas.Embedding

public section
noncomputable section
open Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace AccelerationGradientNorm.OG

@[expose] def clock (n : ℕ) := n - Nat.sqrt n
@[expose] def speed (i : ℕ) : ℝ :=
  if clock (i+1) = clock i then 0 else rgpStep (clock i+1)
@[expose] def delayed (i _ : ℕ) := speed i

lemma tick (i : ℕ) : clock (i+1) = clock i ∨ clock (i+1) = clock i + 1 := by sorry

theorem paused (k : ℕ) : speed (k*k+k+k) = 0 := by sorry

theorem elapsed : Tendsto clock atTop atTop ∧
    Tendsto (fun n : ℕ => (n:ℝ) / clock n) atTop (𝓝 1) := by sorry

theorem increment (i : ℕ) :
    record delayed (i+1) - record delayed i = speed i := by sorry

private lemma reproduce {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ} {n : ℕ} {r : ℝ≥0∞} (hr : realizes E delayed L n r) :
    realizes E rgpTable L (clock n) r := by sorry

theorem optimal_irregular (L : ℝ) (hL : 0 < L) (b : Bool) :
    limsup (scaled delayed L b) atTop = ENNReal.ofReal (1/2) ∧
    ¬ ∃ a : ℝ, Tendsto (fun n => record delayed (n+1) - record delayed n) atTop (𝓝 a) := by sorry

end AccelerationGradientNorm.OG
end
