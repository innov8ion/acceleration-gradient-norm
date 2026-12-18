module

public import AccelerationGradientNorm.Lemmas.Identify
public import AccelerationGradientNorm.Lemmas.Embedding

public section
noncomputable section
open Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace AccelerationGradientNorm.OG

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem updates_unique (m : ℕ) (L : ℝ) (g : E → E) (x y u v : ℕ → E)
    (h : Updates m L g x y) (h' : Updates m L g u v) (e : x 0 = u 0)
    (n : ℕ) (hn : n ≤ m+1) : x n = u n ∧ y n = v n := by sorry

theorem table_iff_updates (m : ℕ) (L : ℝ) (g : E → E) (x : ℕ → E) :
    (∀ k ≤ m+1, x k = x 0 - (1/L) • ∑ i ∈ Finset.range k,
      table (m+1) i k • g (x i)) ↔ ∃ y, Updates m L g x y := by sorry

theorem worst_case_iff [CompleteSpace E] (m : ℕ) (L : ℝ) (r : ℝ≥0∞) :
    realizes E (table (m+1)) L (m+1) r ↔
    ∃ (f : E → ℝ) (g : E → E) (z : E) (x y : ℕ → E),
      ConvexOn ℝ Set.univ f ∧ (∀ w, HasGradientAt f (g w) w) ∧
      (∀ w v, ‖g w - g v‖ ≤ L * ‖w-v‖) ∧ (∀ w, f z ≤ f w) ∧ f z < f (x 0) ∧
      Updates m L g x y ∧ r = ENNReal.ofReal (‖g (x (m+1))‖^2 / (L*(f (x 0)-f z))) := by sorry

end AccelerationGradientNorm.OG
end
