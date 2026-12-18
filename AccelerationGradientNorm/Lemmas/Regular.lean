module

public import AccelerationGradientNorm.Lemmas.RGP
public import AccelerationGradientNorm.Lemmas.Methods

public section
noncomputable section
open Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace AccelerationGradientNorm.OG

@[expose] def unitGD (_ _ : ℕ) : ℝ := 1

theorem unit_record (n : ℕ) : record unitGD n = n := by sorry

private lemma unit_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ) (hL : 0 < L) (n : ℕ)
    {r : ℝ≥0∞} (h : realizes E unitGD L n r) :
    r ≤ ENNReal.ofReal (1/((n:ℝ)+1/2)) := by sorry

theorem unit_exact (L : ℝ) (hL : 0 < L) (b : Bool) (n : ℕ) (hn : 0 < n) :
    performance unitGD L b n = ENNReal.ofReal (1/((n:ℝ)+1/2)) := by sorry

theorem regular_suboptimal (L : ℝ) (hL : 0 < L) (b : Bool) :
    Tendsto (fun n : ℕ => record unitGD n / n) atTop (𝓝 1) ∧
    Tendsto (fun n => record unitGD (n+1) - record unitGD n) atTop (𝓝 1) ∧
    Tendsto (scaled unitGD L b) atTop (𝓝 (ENNReal.ofReal 1)) ∧ 1 / root 1 < 1/2 := by sorry

@[expose] def edge (_ _ : ℕ) : ℝ := 2

theorem regular_unbounded (L : ℝ) (hL : 0 < L) (b : Bool) :
    Tendsto (fun n : ℕ => record edge n / n) atTop (𝓝 2) ∧
    (∀ n, record edge (n+1)-record edge n = 2) ∧
    Tendsto (scaled edge L b) atTop (𝓝 ⊤) := by sorry

end AccelerationGradientNorm.OG
end
