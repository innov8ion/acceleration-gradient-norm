module

public import Mathlib

/-!
# Last-iterate performance of linear-span methods

Vernimmen and Glineur, arXiv:2609.05710v1. A single real table β, indexed by past
gradient i and output row k, is fixed before the run. Only i < k is used. The performance
model assumes L > 0 throughout. The scalar growth lemma is independent of L.
-/

public section

noncomputable section
open Filter
open scoped ENNReal Topology
namespace AccelerationGradientNorm

/-- A realized ratio in (Perf). The position sequence is constrained by (LS) through
the requested horizon. The empty sum at k = 0 gives the initial position back. -/
@[expose] def realizes (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (β : ℕ → ℕ → ℝ) (L : ℝ) (N : ℕ) (r : ℝ≥0∞) : Prop :=
  ∃ (f : E → ℝ) (g : E → E) (z : E) (x : ℕ → E),
    ConvexOn ℝ Set.univ f ∧ (∀ y, HasGradientAt f (g y) y) ∧
    (∀ y w, ‖g y - g w‖ ≤ L * ‖y - w‖) ∧
    (∀ y, f z ≤ f y) ∧ f z < f (x 0) ∧
    (∀ k ≤ N, x k = x 0 - (1 / L) • ∑ i ∈ Finset.range k, β i k • g (x i)) ∧
    r = ENNReal.ofReal (‖g (x N)‖ ^ 2 / (L * (f (x 0) - f z)))

/-- With lineOnly = false this is (Perf) over all positive finite dimensions,
including the real line explicitly. With true only the real line is used. -/
@[expose] def performance (β : ℕ → ℕ → ℝ) (L : ℝ) (lineOnly : Bool) (N : ℕ) : ℝ≥0∞ :=
  sSup {r | realizes ℝ β L N r ∨
    (lineOnly = false ∧ ∃ d : ℕ, 0 < d ∧ realizes (EuclideanSpace ℝ (Fin d)) β L N r)}

/-- The sequence N times the worst-case normalized squared gradient norm. -/
@[expose] def scaled (β : ℕ → ℕ → ℝ) (L : ℝ) (lineOnly : Bool) (N : ℕ) : ℝ≥0∞ :=
  N * performance β L lineOnly N

/-- Largest signed row sum through N, including the empty row of sum zero. -/
@[expose] def record (β : ℕ → ℕ → ℝ) (N : ℕ) : ℝ :=
  (Finset.range (N+1)).sup' Finset.nonempty_range_add_one
    (fun k => ∑ i ∈ Finset.range k, β i k)

/-- The positive fixed point of u ↦ 1 + √(γu) for γ ≥ 0. -/
@[expose] def root (γ : ℝ) : ℝ := (2 + γ + Real.sqrt (γ^2 + 4*γ)) / 2

/-- RGP with the index shifted so that step zero denotes the initial h_{-1}. -/
@[expose] def rgpStep (n : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => ℝ) 0 (fun _ h => 1 + 2 / (1 + Real.sqrt (9 - 4*h))) n

/-- The RGP coefficient table. -/
@[expose] def rgpTable (i _ : ℕ) : ℝ := rgpStep (i+1)

/-- Realized best-so-far ratio, taking the minimum on each trajectory. -/
@[expose] def realizesBest (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (β : ℕ → ℕ → ℝ) (L : ℝ) (N : ℕ) (r : ℝ≥0∞) : Prop :=
  ∃ (f : E → ℝ) (g : E → E) (z : E) (x : ℕ → E),
    ConvexOn ℝ Set.univ f ∧ (∀ y, HasGradientAt f (g y) y) ∧
    (∀ y w, ‖g y - g w‖ ≤ L * ‖y - w‖) ∧
    (∀ y, f z ≤ f y) ∧ f z < f (x 0) ∧
    (∀ k ≤ N, x k = x 0 - (1 / L) • ∑ i ∈ Finset.range k, β i k • g (x i)) ∧
    r = (Finset.range (N+1)).inf' Finset.nonempty_range_add_one
      (fun k => ENNReal.ofReal (‖g (x k)‖ ^ 2 / (L * (f (x 0) - f z))))

/-- Worst-case best-so-far performance in all positive finite dimensions. -/
@[expose] def bestPerformance (β : ℕ → ℕ → ℝ) (L : ℝ) (N : ℕ) : ℝ≥0∞ :=
  sSup {r | realizesBest ℝ β L N r ∨
    ∃ d : ℕ, 0 < d ∧ realizesBest (EuclideanSpace ℝ (Fin d)) β L N r}

open scoped Classical in
/-- Lower asymptotic density among positive horizons. -/
@[expose] def lowerDensity (S : Set ℕ) : ℝ :=
  liminf (fun M : ℕ => (Nat.count (fun n => n + 1 ∈ S) M : ℝ) / M) atTop

/-- The finite-horizon premise of Theorem 11. A separate table is allowed for each m. -/
@[expose] def HasEndpoints (L C p : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ β : ℕ → ℕ → ℝ,
    performance β L false m ≤ ENNReal.ofReal (C / ((m : ℝ) + 1)^p)

end AccelerationGradientNorm
end
