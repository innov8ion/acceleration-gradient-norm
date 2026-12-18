module

public import AccelerationGradientNorm

public section
open Filter
open scoped ENNReal Topology
namespace AccelerationGradientNorm

/-- Lemma 1. For L > 0 the plateau instance gives a lower bound at each positive horizon. -/
theorem plateau (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool) (N : ℕ) (hN : 0 < N) :
    ENNReal.ofReal (1 / (record β N + 1/2)) ≤ performance β L b N :=
  plateau_bound β L hL b N hN

/-- Lemma 2. Threshold crossing for L > 0 at a new record at horizon n+1. -/
theorem crossing (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool) (n : ℕ)
    (h : record β n < record β (n+1)) :
    ENNReal.ofReal ((record β (n+1) - record β n - 1)^2 / (record β n + 1/2)) ≤
      performance β L b (n+1) :=
  crossing_bound β L hL b n h

/-- Lemma 8. Scalar growth under the eventual increment bound for γ > 0. -/
theorem scalar_growth (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) (hm : Monotone B)
    (γ : ℝ) (hγ : 0 < γ)
    (h : ∀ᶠ n in atTop, B (n+1) - B n ≤ 1 + Real.sqrt (γ * (B n + 1/2) / (n+1 : ℝ))) :
    ∀ a : ℝ, root γ < a → ∀ᶠ n : ℕ in atTop, (B n + 1/2) / n ≤ a :=
  scalar_growth_bound B hB hm γ hγ h

/-- Theorem 4. Anytime lower bound for L > 0, including the real line alone. -/
theorem anytime (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool) :
    ENNReal.ofReal (1/2) ≤ limsup (scaled β L b) atTop :=
  anytime_bound β L hL b

/-- Corollary 5. For L > 0, either the limsup of scaled performance is infinite
or the liminf has the stated strictly positive lower bound. Only the finite
branch uses the real value γ. -/
theorem tradeoff (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool) :
    limsup (scaled β L b) atTop = ⊤ ∨
    (∃ γ : ℝ, 0 ≤ γ ∧ limsup (scaled β L b) atTop = ENNReal.ofReal γ ∧
      0 < 1 / root γ ∧ ENNReal.ofReal (1 / root γ) ≤ liminf (scaled β L b) atTop) :=
  tradeoff_bound β L hL b

/-- Proposition 3. -/
theorem regular_growth (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (a : ℝ) (ha : 0 ≤ a)
    (hB : Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 a))
    (hΔ : Tendsto (fun n => record β (n+1) - record β n) atTop (𝓝 a)) :
    ENNReal.ofReal (1/2) ≤ liminf (scaled β L b) atTop :=
  regular_growth_bound β L hL b a ha hB hΔ

/-- Section 3, equality case of Corollary 5. -/
theorem optimal_convergence (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (h : limsup (scaled β L b) atTop = ENNReal.ofReal (1/2)) :
    Tendsto (scaled β L b) atTop (𝓝 (ENNReal.ofReal (1/2))) :=
  optimal_convergence_bound β L hL b h

/-- Corollary 10. -/
theorem rigidity (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (h : limsup (scaled β L b) atTop = ENNReal.ofReal (1/2)) :
    Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 2) ∧
    Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range n, |record β (k+1) - record β k - 2|) / n) atTop (𝓝 0) :=
  rigidity_bound β L hL b h

/-- Appendix D.1, stepsizes and telescope. -/
theorem rgp_steps :
    (∀ k : ℕ, 1 < rgpStep (k+1) ∧ rgpStep (k+1) < 2) ∧
    (∀ N : ℕ, 1 / (2 - rgpStep N) = 1/2 + ∑ i ∈ Finset.range N, rgpStep (i+1)) ∧
    Tendsto rgpStep atTop (𝓝 2) :=
  rgp_steps_bound

/-- Appendix D.1, exact rate. -/
theorem rgp_exact (L : ℝ) (hL : 0 < L) (b : Bool) (N : ℕ) (hN : 0 < N) :
    performance rgpTable L b N = ENNReal.ofReal (2 - rgpStep N) :=
  rgp_exact_bound L hL b N hN

/-- Appendix D.1, the common quadratic with x₀ = 1. -/
theorem rgp_quadratic (L : ℝ) (hL : 0 < L) (b : Bool) :
    let f : ℝ → ℝ := fun y => L * y^2 / 2
    let g : ℝ → ℝ := fun y => L * y
    ConvexOn ℝ Set.univ f ∧ (∀ y, HasGradientAt f (g y) y) ∧
    (∀ y w, ‖g y - g w‖ ≤ L * ‖y - w‖) ∧ (∀ y, f 0 ≤ f y) ∧ f 0 < f 1 ∧
    ∃ x : ℕ → ℝ, x 0 = 1 ∧
      (∀ k, x k = x 0 - (1 / L) • ∑ i ∈ Finset.range k, rgpTable i k • g (x i)) ∧
      ∀ N : ℕ, 0 < N → performance rgpTable L b N =
        ENNReal.ofReal (‖g (x N)‖^2 / (L * (f (x 0) - f 0))) :=
  rgp_quadratic_bound L hL b

/-- Section 3 and Remark 9. -/
theorem rgp_attainment (L : ℝ) (hL : 0 < L) (b : Bool) :
    Tendsto (scaled rgpTable L b) atTop (𝓝 (ENNReal.ofReal (1/2))) ∧
    (⨅ β : ℕ → ℕ → ℝ, limsup (scaled β L b) atTop) = ENNReal.ofReal (1/2) :=
  rgp_attainment_bound L hL b

/-- Appendix E, finite-horizon rate needed for the applications. -/
theorem finite_acceleration (L : ℝ) (hL : 0 < L) : HasEndpoints L 4 2 :=
  finite_acceleration_bound L hL

/-- Theorem 11(i), with a predetermined selector. -/
theorem transfer_best (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (h : HasEndpoints L C p) :
    ∃ (β : ℕ → ℕ → ℝ) (sel : ℕ → ℕ), (∀ n, sel n ≤ n) ∧
      ∀ n : ℕ, 0 < n → bestPerformance β L n ≤ performance β L false (sel n) ∧
        performance β L false (sel n) ≤ ENNReal.ofReal (C * (4:ℝ)^p / ((n:ℝ)+1)^p) :=
  transfer_best_bound L C p hL hC hp h

/-- Theorem 11(ii). -/
theorem transfer_fixed (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (h : HasEndpoints L C p) (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = r ∧
      limsup (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^p) * performance β L false n)
        (atTop ⊓ Filter.principal S) ≤ ENNReal.ofReal (C * (2:ℝ)^p * ((1+r)/(1-r))^p) :=
  transfer_fixed_bound L C p hL hC hp h r hr hr'

/-- Theorem 11(iii). -/
theorem transfer_one (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (h : HasEndpoints L C p) (ω : ℕ → ℝ) (hm : Monotone ω)
    (hw : ∀ n, 1 ≤ ω n) (ht : Tendsto ω atTop atTop) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = 1 ∧
      ∀ n ∈ S, 0 < n ∧ performance β L false n ≤ ENNReal.ofReal (ω n / (n:ℝ)^p) :=
  transfer_one_bound L C p hL hC hp h ω hm hw ht

/-- Theorem 6. -/
theorem density_one (L : ℝ) (hL : 0 < L) (ω : ℕ → ℝ) (hm : Monotone ω)
    (hw : ∀ n, 1 ≤ ω n) (ht : Tendsto ω atTop atTop) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = 1 ∧
      ∀ n ∈ S, 0 < n ∧ performance β L false n ≤ ENNReal.ofReal (ω n / (n:ℝ)^2) :=
  density_one_bound L hL ω hm hw ht

/-- Proposition 7. -/
theorem best_so_far (L : ℝ) (hL : 0 < L) :
    ∃ (β : ℕ → ℕ → ℝ) (sel : ℕ → ℕ), (∀ n, sel n ≤ n) ∧
      ∀ n : ℕ, 0 < n → bestPerformance β L n ≤ performance β L false (sel n) ∧
        performance β L false (sel n) ≤ ENNReal.ofReal (64 / ((n:ℝ)+1)^2) :=
  best_so_far_bound L hL

/-- Section 4, dyadic endpoints and the pointwise conjecture. -/
theorem sparse_acceleration (L : ℝ) (hL : 0 < L) :
    (∃ β : ℕ → ℕ → ℝ,
      (∀ j : ℕ, let n : ℕ := 2^(j+1) - 1;
        performance β L false n ≤ ENNReal.ofReal (16 / ((n:ℝ)+3)^2)) ∧
      liminf (scaled β L false) atTop = 0 ∧ limsup (scaled β L false) atTop = ⊤) ∧
    (⨅ β : ℕ → ℕ → ℝ, liminf (scaled β L false) atTop) = 0 :=
  sparse_acceleration_bound L hL

theorem logarithmic_restarts (L : ℝ) (hL : 0 < L) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = 1 ∧
      (∀ n ∈ S, 0 < n ∧ record β n = record β (n-1) ∧
        performance β L false n ≤ ENNReal.ofReal ((1 + Real.log n) / (n:ℝ)^2)) ∧
      Tendsto (scaled β L false) (atTop ⊓ Filter.principal S) (𝓝 0) ∧
      (∀ k : ℕ, ENNReal.ofReal (1/2) ≤ performance β L false (2^k)) ∧
      Tendsto (fun k : ℕ => scaled β L false (2^k)) atTop (𝓝 ⊤) :=
  logarithmic_restarts_proof L hL

theorem slope_bound (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (a : ℝ) (ha : 0 < a)
    (hB : Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 a))
    (hΔ : Tendsto (fun n => record β (n+1) - record β n) atTop (𝓝 a)) :
    let M := max (1/a) ((a-1)^2/a)
    1/2 ≤ M ∧ (M = 1/2 ↔ a = 2) ∧ ENNReal.ofReal M ≤ liminf (scaled β L b) atTop :=
  slope_bound_proof β L hL b a ha hB hΔ

theorem zero_slope (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (hB : Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 0)) :
    Tendsto (scaled β L b) atTop (𝓝 ⊤) :=
  zero_slope_proof β L hL b hB

theorem small_record (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (h : ∀ a : ℝ, 2 < a → ∀ᶠ n : ℕ in atTop, record β n / n ≤ a) :
    ENNReal.ofReal (1/2) ≤ liminf (scaled β L b) atTop :=
  small_record_proof β L hL b h

theorem gd_records (h : ℕ → ℝ) (hp : ∀ i, 0 < h i) :
    let β := fun i (_ : ℕ) => h i
    (∀ n, record β n = ∑ i ∈ Finset.range n, h i) ∧
    (∀ n, record β (n+1) - record β n = h n) ∧
    ∀ a : ℝ, Tendsto h atTop (𝓝 a) → Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 a) :=
  gd_records_proof h hp

theorem gd_concentration (h : ℕ → ℝ) (hp : ∀ i, 0 < h i) (L : ℝ) (hL : 0 < L)
    (b : Bool) (ho : limsup (scaled (fun i _ => h i) L b) atTop = ENNReal.ofReal (1/2))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (((Finset.range n).filter fun i => ε ≤ |h i - 2|).card : ℝ) / n)
      atTop (𝓝 0) :=
  gd_concentration_proof h hp L hL b ho ε hε

theorem heavy_ball_records (β : ℕ → ℕ → ℝ) (α μ : ℝ) (ha : 0 < α) (hm : |μ| < 1)
    (hr : ∀ᶠ n in atTop, ∀ i < n+2, β i (n+2) =
      (if i < n+1 then (1+μ)*β i (n+1) else 0) -
      (if i < n then μ*β i n else 0) + (if i = n+1 then α else 0)) :
    (∀ᶠ n in atTop, record β n = ∑ i ∈ Finset.range n, β i n) ∧
    Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 (α/(1-μ))) ∧
    Tendsto (fun n => record β (n+1) - record β n) atTop (𝓝 (α/(1-μ))) :=
  heavy_ball_records_proof β α μ ha hm hr

theorem one_step (L : ℝ) (hL : 0 < L) (b : Bool) :
    (∀ β, ENNReal.ofReal (1/2) ≤ performance β L b 1) ∧
    performance rgpTable L b 1 = ENNReal.ofReal (1/2) :=
  one_step_proof L hL b

theorem displacement (β : ℕ → ℕ → ℝ) (L C p : ℝ) (hL : 0 < L) (hC : 0 < C)
    (hp : 0 < p) (b : Bool) (m : ℕ) (hm : 0 < m)
    (h : performance β L b m ≤ ENNReal.ofReal (C / ((m:ℝ)+1)^p)) :
    ((m:ℝ)+1)^p / C - 1/2 ≤ record β m :=
  displacement_proof β L C p hL hC hp b m hm h

theorem rgp_identities :
    (∀ n, 2 * ∏ i ∈ Finset.range n, (1 - rgpStep (i+1))^2 = 2 - rgpStep n) ∧
    Tendsto (fun n : ℕ => (1/2 + ∑ i ∈ Finset.range n, rgpStep (i+1)) / n) atTop (𝓝 2) ∧
    Tendsto (fun n : ℕ => (n:ℝ) * (2 - rgpStep n)) atTop (𝓝 (1/2)) :=
  rgp_identities_proof

open OG

/-- OGM-G in the realized-ratio model. -/
theorem ogmg_iff (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (m : ℕ) (L : ℝ) (_hL : 0 < L) (r : ℝ≥0∞) :
    realizes E (table (m+1)) L (m+1) r ↔
    ∃ (f : E → ℝ) (g : E → E) (z : E) (x y : ℕ → E),
      ConvexOn ℝ Set.univ f ∧ (∀ w, HasGradientAt f (g w) w) ∧
      (∀ w v, ‖g w - g v‖ ≤ L * ‖w-v‖) ∧ (∀ w, f z ≤ f w) ∧ f z < f (x 0) ∧
      Updates m L g x y ∧ r = ENNReal.ofReal (‖g (x (m+1))‖^2 / (L*(f (x 0)-f z))) :=
  OG.worst_case_iff m L r

/-- Finite OGM-G rates at horizon m+1. -/
theorem ogmg_rate (L : ℝ) (hL : 0 < L) (m : ℕ) :
    performance (table (m+1)) L false (m+1) ≤ ENNReal.ofReal (2 / first m ^ 2) ∧
    performance (table (m+1)) L false (m+1) ≤ ENNReal.ofReal (4 / ((m:ℝ)+2)^2) := by
  refine ⟨OG.exact_upper m L hL, ?_⟩
  simpa only [Real.rpow_two, Nat.cast_succ, add_assoc, one_add_one_eq_two] using
    OG.bound L hL (m+1) (Nat.succ_pos m)

theorem ogmg_sparse (L : ℝ) (hL : 0 < L) :
    (∃ β : ℕ → ℕ → ℝ,
      β = dyadic ∧ (∀ j : ℕ, let n : ℕ := 2^(j+1) - 1;
        performance β L false n ≤ ENNReal.ofReal (16 / ((n:ℝ)+3)^2)) ∧
      liminf (scaled β L false) atTop = 0 ∧ limsup (scaled β L false) atTop = ⊤) ∧
    (⨅ β : ℕ → ℕ → ℝ, liminf (scaled β L false) atTop) = 0 :=
  OG.sparse_acceleration_bound L hL

theorem ogmg_best (L : ℝ) (hL : 0 < L) :
    ∃ sel : ℕ → ℕ, (∀ n, sel n ≤ n) ∧
      ∀ n : ℕ, 0 < n → bestPerformance dyadic L n ≤ performance dyadic L false (sel n) ∧
        performance dyadic L false (sel n) ≤ ENNReal.ofReal (64 / ((n:ℝ)+1)^2) :=
  OG.best64 L hL

theorem ogmg_fixed (L r : ℝ) (hL : 0 < L) (hr : 0 < r) (hr' : r < 1) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), β = blocks (fun k => ⌈(1-r)/(1+r) * 2^k⌉₊) ∧ lowerDensity S = r ∧
      limsup (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^2) * performance β L false n)
        (atTop ⊓ Filter.principal S) ≤ ENNReal.ofReal (16 * ((1+r)/(1-r))^2) :=
  OG.fixed_acceleration L r hL hr hr'

theorem ogmg_spikes (L : ℝ) (hL : 0 < L) (ω : ℕ → ℝ) (hm : Monotone ω)
    (hw : ∀ n, 1 ≤ ω n) (ht : Tendsto ω atTop atTop) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), β = blocks (lengths 4 2 ω) ∧ lowerDensity S = 1 ∧
      (∀ n ∈ S, 0 < n ∧ record β n = record β (n-1) ∧
        performance β L false n ≤ ENNReal.ofReal (ω n / (n:ℝ)^2)) ∧
      (∀ k : ℕ, ENNReal.ofReal (1/2) ≤ performance β L false (2^k)) ∧
      Tendsto (fun k : ℕ => scaled β L false (2^k)) atTop (𝓝 ⊤) :=
  OG.density_spikes L hL ω hm hw ht

theorem ogmg_log (L : ℝ) (hL : 0 < L) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), β = blocks (lengths 4 2 (fun n => 1 + Real.log n)) ∧ lowerDensity S = 1 ∧
      (∀ n ∈ S, 0 < n ∧ record β n = record β (n-1) ∧
        performance β L false n ≤ ENNReal.ofReal ((1 + Real.log n) / (n:ℝ)^2)) ∧
      Tendsto (scaled β L false) (atTop ⊓ Filter.principal S) (𝓝 0) ∧
      (∀ k : ℕ, ENNReal.ofReal (1/2) ≤ performance β L false (2^k)) ∧
      Tendsto (fun k : ℕ => scaled β L false (2^k)) atTop (𝓝 ⊤) :=
  OG.logarithmic_restarts_proof L hL

/-- Appendix B. Separation of the hypotheses and comparison of the two guarantees. -/
theorem separation (L : ℝ) (hL : 0 < L) (b : Bool) :
    (¬ ∀ β, Regular β → FiniteCap β L b) ∧
    (¬ ∀ β, FiniteCap β L b → Regular β) ∧
    (∃ β, ¬ Regular β ∧ limsup (scaled β L b) atTop = ENNReal.ofReal (1/2) ∧
      liminf (scaled β L b) atTop = ENNReal.ofReal (1/2)) ∧
    (∃ β, Regular β ∧ limsup (scaled β L b) atTop = ENNReal.ofReal 1 ∧
      ENNReal.ofReal (1 / root 1) < ENNReal.ofReal (1/2) ∧
      ENNReal.ofReal (1/2) ≤ liminf (scaled β L b) atTop) :=
  OG.separate L hL b

/-- Section 4, footnote to Proposition 7. A smaller constant with a fixed selector. -/
theorem chained_selector :
    ∃ (β : ℕ → ℕ → ℝ) (sel : ℕ → ℕ), (∀ n, sel n ≤ n) ∧
      ∀ L : ℝ, 0 < L → ∀ n : ℕ, 0 < n →
        bestPerformance β L n ≤ performance β L false (sel n) ∧
        performance β L false (sel n) ≤ ENNReal.ofReal (36 / ((n:ℝ)+1)^2) := by
  exact ⟨OG.Carry.chain, OG.Carry.selector, (OG.Carry.selected36 1 one_pos).1,
    fun L hL => (OG.Carry.selected36 L hL).2⟩

end AccelerationGradientNorm
end
