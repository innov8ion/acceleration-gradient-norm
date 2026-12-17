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

/-- Lemma 1. For L > 0 the plateau instance gives a lower bound at each positive horizon. -/
theorem plateau (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool) (N : ℕ) (hN : 0 < N) :
    ENNReal.ofReal (1 / (record β N + 1/2)) ≤ performance β L b N := by
  sorry

/-- Lemma 2. Threshold crossing for L > 0 at a new record at horizon n+1. -/
theorem crossing (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool) (n : ℕ)
    (h : record β n < record β (n+1)) :
    ENNReal.ofReal ((record β (n+1) - record β n - 1)^2 / (record β n + 1/2)) ≤
      performance β L b (n+1) := by
  sorry

/-- Lemma 8. Scalar growth under the eventual increment bound for γ > 0. -/
theorem scalar_growth (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) (hm : Monotone B)
    (γ : ℝ) (hγ : 0 < γ)
    (h : ∀ᶠ n in atTop, B (n+1) - B n ≤ 1 + Real.sqrt (γ * (B n + 1/2) / (n+1 : ℝ))) :
    ∀ a : ℝ, root γ < a → ∀ᶠ n : ℕ in atTop, (B n + 1/2) / n ≤ a := by
  sorry

/-- Theorem 4. Anytime lower bound for L > 0, including the real line alone. -/
theorem anytime (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool) :
    ENNReal.ofReal (1/2) ≤ limsup (scaled β L b) atTop := by
  sorry

/-- Corollary 5. For L > 0, either the limsup of scaled performance is infinite
or the liminf has the stated strictly positive lower bound. Only the finite
branch uses the real value γ. -/
theorem tradeoff (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool) :
    limsup (scaled β L b) atTop = ⊤ ∨
    (∃ γ : ℝ, 0 ≤ γ ∧ limsup (scaled β L b) atTop = ENNReal.ofReal γ ∧
      0 < 1 / root γ ∧ ENNReal.ofReal (1 / root γ) ≤ liminf (scaled β L b) atTop) := by
  sorry

/-- Proposition 3. -/
theorem regular_growth (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (a : ℝ) (ha : 0 ≤ a)
    (hB : Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 a))
    (hΔ : Tendsto (fun n => record β (n+1) - record β n) atTop (𝓝 a)) :
    ENNReal.ofReal (1/2) ≤ liminf (scaled β L b) atTop := by
  sorry

/-- Section 3, equality case of Corollary 5. -/
theorem optimal_convergence (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (h : limsup (scaled β L b) atTop = ENNReal.ofReal (1/2)) :
    Tendsto (scaled β L b) atTop (𝓝 (ENNReal.ofReal (1/2))) := by
  sorry

/-- Corollary 10. -/
theorem rigidity (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (h : limsup (scaled β L b) atTop = ENNReal.ofReal (1/2)) :
    Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 2) ∧
    Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range n, |record β (k+1) - record β k - 2|) / n) atTop (𝓝 0) := by
  sorry

/-- Appendix D.1, stepsizes and telescope. -/
theorem rgp_steps :
    (∀ k : ℕ, 1 < rgpStep (k+1) ∧ rgpStep (k+1) < 2) ∧
    (∀ N : ℕ, 1 / (2 - rgpStep N) = 1/2 + ∑ i ∈ Finset.range N, rgpStep (i+1)) ∧
    Tendsto rgpStep atTop (𝓝 2) := by
  sorry

/-- Appendix D.1, exact rate. -/
theorem rgp_exact (L : ℝ) (hL : 0 < L) (b : Bool) (N : ℕ) (hN : 0 < N) :
    performance rgpTable L b N = ENNReal.ofReal (2 - rgpStep N) := by
  sorry

/-- Appendix D.1, the common quadratic with x₀ = 1. -/
theorem rgp_quadratic (L : ℝ) (hL : 0 < L) (b : Bool) :
    let f : ℝ → ℝ := fun y => L * y^2 / 2
    let g : ℝ → ℝ := fun y => L * y
    ConvexOn ℝ Set.univ f ∧ (∀ y, HasGradientAt f (g y) y) ∧
    (∀ y w, ‖g y - g w‖ ≤ L * ‖y - w‖) ∧ (∀ y, f 0 ≤ f y) ∧ f 0 < f 1 ∧
    ∃ x : ℕ → ℝ, x 0 = 1 ∧
      (∀ k, x k = x 0 - (1 / L) • ∑ i ∈ Finset.range k, rgpTable i k • g (x i)) ∧
      ∀ N : ℕ, 0 < N → performance rgpTable L b N =
        ENNReal.ofReal (‖g (x N)‖^2 / (L * (f (x 0) - f 0))) := by
  sorry

/-- Section 3 and Remark 9. -/
theorem rgp_attainment (L : ℝ) (hL : 0 < L) (b : Bool) :
    Tendsto (scaled rgpTable L b) atTop (𝓝 (ENNReal.ofReal (1/2))) ∧
    (⨅ β : ℕ → ℕ → ℝ, limsup (scaled β L b) atTop) = ENNReal.ofReal (1/2) := by
  sorry

/-- Appendix E, finite-horizon rate needed for the applications. -/
theorem finite_acceleration (L : ℝ) (hL : 0 < L) : HasEndpoints L 4 2 := by
  sorry

/-- Theorem 11(i), with a predetermined selector. -/
theorem transfer_best (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (h : HasEndpoints L C p) :
    ∃ (β : ℕ → ℕ → ℝ) (sel : ℕ → ℕ), (∀ n, sel n ≤ n) ∧
      ∀ n : ℕ, 0 < n → bestPerformance β L n ≤ performance β L false (sel n) ∧
        performance β L false (sel n) ≤ ENNReal.ofReal (C * (4:ℝ)^p / ((n:ℝ)+1)^p) := by
  sorry

/-- Theorem 11(ii). -/
theorem transfer_fixed (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (h : HasEndpoints L C p) (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = r ∧
      limsup (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^p) * performance β L false n)
        (atTop ⊓ Filter.principal S) ≤ ENNReal.ofReal (C * (2:ℝ)^p * ((1+r)/(1-r))^p) := by
  sorry

/-- Theorem 11(iii). -/
theorem transfer_one (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (h : HasEndpoints L C p) (ω : ℕ → ℝ) (hm : Monotone ω)
    (hw : ∀ n, 1 ≤ ω n) (ht : Tendsto ω atTop atTop) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = 1 ∧
      ∀ n ∈ S, 0 < n ∧ performance β L false n ≤ ENNReal.ofReal (ω n / (n:ℝ)^p) := by
  sorry

/-- Theorem 6. -/
theorem density_one (L : ℝ) (hL : 0 < L) (ω : ℕ → ℝ) (hm : Monotone ω)
    (hw : ∀ n, 1 ≤ ω n) (ht : Tendsto ω atTop atTop) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = 1 ∧
      ∀ n ∈ S, 0 < n ∧ performance β L false n ≤ ENNReal.ofReal (ω n / (n:ℝ)^2) := by
  sorry

/-- Proposition 7. -/
theorem best_so_far (L : ℝ) (hL : 0 < L) :
    ∃ (β : ℕ → ℕ → ℝ) (sel : ℕ → ℕ), (∀ n, sel n ≤ n) ∧
      ∀ n : ℕ, 0 < n → bestPerformance β L n ≤ performance β L false (sel n) ∧
        performance β L false (sel n) ≤ ENNReal.ofReal (64 / ((n:ℝ)+1)^2) := by
  sorry

/-- Section 4, dyadic endpoints and the pointwise conjecture. -/
theorem sparse_acceleration (L : ℝ) (hL : 0 < L) :
    (∃ β : ℕ → ℕ → ℝ,
      (∀ j : ℕ, let n : ℕ := 2^(j+1) - 1;
        performance β L false n ≤ ENNReal.ofReal (16 / ((n:ℝ)+3)^2)) ∧
      liminf (scaled β L false) atTop = 0 ∧ limsup (scaled β L false) atTop = ⊤) ∧
    (⨅ β : ℕ → ℕ → ℝ, liminf (scaled β L false) atTop) = 0 := by
  sorry

theorem logarithmic_restarts (L : ℝ) (hL : 0 < L) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = 1 ∧
      (∀ n ∈ S, 0 < n ∧ record β n = record β (n-1) ∧
        performance β L false n ≤ ENNReal.ofReal ((1 + Real.log n) / (n:ℝ)^2)) ∧
      Tendsto (scaled β L false) (atTop ⊓ Filter.principal S) (𝓝 0) ∧
      (∀ k : ℕ, ENNReal.ofReal (1/2) ≤ performance β L false (2^k)) ∧
      Tendsto (fun k : ℕ => scaled β L false (2^k)) atTop (𝓝 ⊤) := by
  sorry

theorem slope_bound (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (a : ℝ) (ha : 0 < a)
    (hB : Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 a))
    (hΔ : Tendsto (fun n => record β (n+1) - record β n) atTop (𝓝 a)) :
    let M := max (1/a) ((a-1)^2/a)
    1/2 ≤ M ∧ (M = 1/2 ↔ a = 2) ∧ ENNReal.ofReal M ≤ liminf (scaled β L b) atTop := by
  sorry

theorem zero_slope (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (hB : Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 0)) :
    Tendsto (scaled β L b) atTop (𝓝 ⊤) := by
  sorry

theorem small_record (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (h : ∀ a : ℝ, 2 < a → ∀ᶠ n : ℕ in atTop, record β n / n ≤ a) :
    ENNReal.ofReal (1/2) ≤ liminf (scaled β L b) atTop := by
  sorry

theorem gd_records (h : ℕ → ℝ) (hp : ∀ i, 0 < h i) :
    let β := fun i (_ : ℕ) => h i
    (∀ n, record β n = ∑ i ∈ Finset.range n, h i) ∧
    (∀ n, record β (n+1) - record β n = h n) ∧
    ∀ a : ℝ, Tendsto h atTop (𝓝 a) → Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 a) := by
  sorry

theorem gd_concentration (h : ℕ → ℝ) (hp : ∀ i, 0 < h i) (L : ℝ) (hL : 0 < L)
    (b : Bool) (ho : limsup (scaled (fun i _ => h i) L b) atTop = ENNReal.ofReal (1/2))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (((Finset.range n).filter fun i => ε ≤ |h i - 2|).card : ℝ) / n)
      atTop (𝓝 0) := by
  sorry

theorem heavy_ball_records (β : ℕ → ℕ → ℝ) (α μ : ℝ) (ha : 0 < α) (hm : |μ| < 1)
    (hr : ∀ᶠ n in atTop, ∀ i < n+2, β i (n+2) =
      (if i < n+1 then (1+μ)*β i (n+1) else 0) -
      (if i < n then μ*β i n else 0) + (if i = n+1 then α else 0)) :
    (∀ᶠ n in atTop, record β n = ∑ i ∈ Finset.range n, β i n) ∧
    Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 (α/(1-μ))) ∧
    Tendsto (fun n => record β (n+1) - record β n) atTop (𝓝 (α/(1-μ))) := by
  sorry

theorem one_step (L : ℝ) (hL : 0 < L) (b : Bool) :
    (∀ β, ENNReal.ofReal (1/2) ≤ performance β L b 1) ∧
    performance rgpTable L b 1 = ENNReal.ofReal (1/2) := by
  sorry

theorem displacement (β : ℕ → ℕ → ℝ) (L C p : ℝ) (hL : 0 < L) (hC : 0 < C)
    (hp : 0 < p) (b : Bool) (m : ℕ) (hm : 0 < m)
    (h : performance β L b m ≤ ENNReal.ofReal (C / ((m:ℝ)+1)^p)) :
    ((m:ℝ)+1)^p / C - 1/2 ≤ record β m := by
  sorry

theorem rgp_identities :
    (∀ n, 2 * ∏ i ∈ Finset.range n, (1 - rgpStep (i+1))^2 = 2 - rgpStep n) ∧
    Tendsto (fun n : ℕ => (1/2 + ∑ i ∈ Finset.range n, rgpStep (i+1)) / n) atTop (𝓝 2) ∧
    Tendsto (fun n : ℕ => (n:ℝ) * (2 - rgpStep n)) atTop (𝓝 (1/2)) := by
  sorry

end AccelerationGradientNorm
end
