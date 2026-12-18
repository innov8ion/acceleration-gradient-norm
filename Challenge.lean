module
public import Mathlib
public section
noncomputable section
open Filter
open scoped ENNReal Topology
namespace AccelerationGradientNorm

@[expose] def realizes (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (β : ℕ → ℕ → ℝ) (L : ℝ) (N : ℕ) (r : ℝ≥0∞) : Prop :=
  ∃ (f : E → ℝ) (g : E → E) (z : E) (x : ℕ → E),
    ConvexOn ℝ Set.univ f ∧ (∀ y, HasGradientAt f (g y) y) ∧
    (∀ y w, ‖g y - g w‖ ≤ L * ‖y - w‖) ∧
    (∀ y, f z ≤ f y) ∧ f z < f (x 0) ∧
    (∀ k ≤ N, x k = x 0 - (1 / L) • ∑ i ∈ Finset.range k, β i k • g (x i)) ∧
    r = ENNReal.ofReal (‖g (x N)‖ ^ 2 / (L * (f (x 0) - f z)))
@[expose] def performance (β : ℕ → ℕ → ℝ) (L : ℝ) (lineOnly : Bool) (N : ℕ) : ℝ≥0∞ :=
  sSup {r | realizes ℝ β L N r ∨
    (lineOnly = false ∧ ∃ d : ℕ, 0 < d ∧ realizes (EuclideanSpace ℝ (Fin d)) β L N r)}
@[expose] def scaled (β : ℕ → ℕ → ℝ) (L : ℝ) (lineOnly : Bool) (N : ℕ) : ℝ≥0∞ :=
  N * performance β L lineOnly N
@[expose] def record (β : ℕ → ℕ → ℝ) (N : ℕ) : ℝ :=
  (Finset.range (N+1)).sup' Finset.nonempty_range_add_one
    (fun k => ∑ i ∈ Finset.range k, β i k)
@[expose] def root (γ : ℝ) : ℝ := (2 + γ + Real.sqrt (γ^2 + 4*γ)) / 2
@[expose] def rgpStep (n : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => ℝ) 0 (fun _ h => 1 + 2 / (1 + Real.sqrt (9 - 4*h))) n
@[expose] def rgpTable (i _ : ℕ) : ℝ := rgpStep (i+1)

@[expose] def realizesBest (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (β : ℕ → ℕ → ℝ) (L : ℝ) (N : ℕ) (r : ℝ≥0∞) : Prop :=
  ∃ (f : E → ℝ) (g : E → E) (z : E) (x : ℕ → E),
    ConvexOn ℝ Set.univ f ∧ (∀ y, HasGradientAt f (g y) y) ∧
    (∀ y w, ‖g y - g w‖ ≤ L * ‖y - w‖) ∧
    (∀ y, f z ≤ f y) ∧ f z < f (x 0) ∧
    (∀ k ≤ N, x k = x 0 - (1 / L) • ∑ i ∈ Finset.range k, β i k • g (x i)) ∧
    r = (Finset.range (N+1)).inf' Finset.nonempty_range_add_one
      (fun k => ENNReal.ofReal (‖g (x k)‖ ^ 2 / (L * (f (x 0) - f z))))
@[expose] def bestPerformance (β : ℕ → ℕ → ℝ) (L : ℝ) (N : ℕ) : ℝ≥0∞ :=
  sSup {r | realizesBest ℝ β L N r ∨
    ∃ d : ℕ, 0 < d ∧ realizesBest (EuclideanSpace ℝ (Fin d)) β L N r}
open scoped Classical in
@[expose] def lowerDensity (S : Set ℕ) : ℝ :=
  liminf (fun M : ℕ => (Nat.count (fun n => n + 1 ∈ S) M : ℝ) / M) atTop
@[expose] def HasEndpoints (L C p : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ β : ℕ → ℕ → ℝ,
    performance β L false m ≤ ENNReal.ofReal (C / ((m : ℝ) + 1)^p)

namespace OG
-- N = m+1. The ordinary backward sequence ends at 1. Only θ₀ uses the factor 8.
@[expose] def seqT (n : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => ℝ) 1 (fun _ t => (1 + Real.sqrt (1 + 4*t^2))/2) n
@[expose] def first (m : ℕ) := (1 + Real.sqrt (1+8*seqT m^2))/2
@[expose] def θ (m i : ℕ) := if i = 0 then first m else seqT (m-(i-1))
@[expose] def B (u v : ℝ) := ((u-1)*(2*v-1))/(u*(2*u-1))
@[expose] def G (u v : ℝ) := (2*v-1)/(2*u-1)
@[expose] def Updates {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : ℕ) (L : ℝ) (g : E → E) (x y : ℕ → E) : Prop :=
  y 0 = x 0 ∧ ∀ i ≤ m,
    y (i+1) = x i - (1/L) • g (x i) ∧
    x (i+1) = y (i+1) + B (θ m i) (θ m (i+1)) • (y (i+1)-y i) +
      G (θ m i) (θ m (i+1)) • (y (i+1)-x i)

-- The accumulated rows use a weighted sum of gradients through the current step.
@[expose] def coeff (w c : ℕ → ℝ) (j n : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => ℝ) 0 (fun i b =>
    if j ≤ i then b + (if j = i then 1 else 0) + c i * w j else 0) n
@[expose] def weight (m i : ℕ) : ℝ := 1 / seqT (m-i)^2
@[expose] def mult (m i : ℕ) : ℝ := seqT (m-i)^2 * (2 * seqT (m-i)-1)
@[expose] def init (m : ℕ) := 1 / (first m * seqT m ^ 2)
@[expose] def delta (m j : ℕ) : ℝ := if j = 0 then init m else weight m j - weight m (j-1)
@[expose] def table (N : ℕ) := coeff (delta (N-1)) (mult (N-1))

-- Epoch k starts at 2^k. Use column zero for the initial gradient and cap at row m k.
@[expose] def epochRow (a : ℕ → ℕ → ℝ) (P t i : ℕ) : ℝ :=
  if i = 0 then a 0 (t + 1)
  else if P ≤ i ∧ i < P + t then a (i - P + 1) (t + 1) else 0
@[expose] def epochTable (a : ℕ → ℕ → ℕ → ℝ) (m : ℕ → ℕ) (i n : ℕ) : ℝ :=
  let k := Nat.log 2 n
  epochRow (a k) (2^k) (min (n - 2^k) (m k - 1)) i
@[expose] def blocks (m : ℕ → ℕ) := epochTable (fun k => table (m k)) m
@[expose] def dyadic := blocks (fun j => 2^j)
@[expose] def lengths (C p : ℝ) (ω : ℕ → ℝ) (k : ℕ) :=
  ⌈min ((C * (2:ℝ)^p / ω (2^k)) ^ p⁻¹) 1 * 2^k⌉₊

@[expose] def Regular (β : ℕ → ℕ → ℝ) : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧ Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 a) ∧
    Tendsto (fun n => record β (n+1) - record β n) atTop (𝓝 a)
@[expose] def FiniteCap (β : ℕ → ℕ → ℝ) (L : ℝ) (b : Bool) : Prop :=
  limsup (scaled β L b) atTop ≠ ⊤
end OG

theorem plateau (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool) (N : ℕ) (hN : 0 < N) :
    ENNReal.ofReal (1 / (record β N + 1/2)) ≤ performance β L b N := by sorry
theorem crossing (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool) (n : ℕ)
    (h : record β n < record β (n+1)) :
    ENNReal.ofReal ((record β (n+1) - record β n - 1)^2 / (record β n + 1/2)) ≤
      performance β L b (n+1) := by sorry
theorem scalar_growth (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) (hm : Monotone B)
    (γ : ℝ) (hγ : 0 < γ)
    (h : ∀ᶠ n in atTop, B (n+1) - B n ≤ 1 + Real.sqrt (γ * (B n + 1/2) / (n+1 : ℝ))) :
    ∀ a : ℝ, root γ < a → ∀ᶠ n : ℕ in atTop, (B n + 1/2) / n ≤ a := by sorry
theorem anytime (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool) :
    ENNReal.ofReal (1/2) ≤ limsup (scaled β L b) atTop := by sorry
theorem tradeoff (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool) :
    limsup (scaled β L b) atTop = ⊤ ∨
    (∃ γ : ℝ, 0 ≤ γ ∧ limsup (scaled β L b) atTop = ENNReal.ofReal γ ∧
      0 < 1 / root γ ∧ ENNReal.ofReal (1 / root γ) ≤ liminf (scaled β L b) atTop) := by sorry

theorem regular_growth (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (a : ℝ) (ha : 0 ≤ a)
    (hB : Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 a))
    (hΔ : Tendsto (fun n => record β (n+1) - record β n) atTop (𝓝 a)) :
    ENNReal.ofReal (1/2) ≤ liminf (scaled β L b) atTop := by sorry
theorem optimal_convergence (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (h : limsup (scaled β L b) atTop = ENNReal.ofReal (1/2)) :
    Tendsto (scaled β L b) atTop (𝓝 (ENNReal.ofReal (1/2))) := by sorry
theorem rigidity (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (h : limsup (scaled β L b) atTop = ENNReal.ofReal (1/2)) :
    Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 2) ∧
    Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range n, |record β (k+1) - record β k - 2|) / n) atTop (𝓝 0) := by sorry

theorem rgp_steps :
    (∀ k : ℕ, 1 < rgpStep (k+1) ∧ rgpStep (k+1) < 2) ∧
    (∀ N : ℕ, 1 / (2 - rgpStep N) = 1/2 + ∑ i ∈ Finset.range N, rgpStep (i+1)) ∧
    Tendsto rgpStep atTop (𝓝 2) := by sorry
theorem rgp_exact (L : ℝ) (hL : 0 < L) (b : Bool) (N : ℕ) (hN : 0 < N) :
    performance rgpTable L b N = ENNReal.ofReal (2 - rgpStep N) := by sorry

theorem rgp_quadratic (L : ℝ) (hL : 0 < L) (b : Bool) :
    let f : ℝ → ℝ := fun y => L * y^2 / 2
    let g : ℝ → ℝ := fun y => L * y
    ConvexOn ℝ Set.univ f ∧ (∀ y, HasGradientAt f (g y) y) ∧
    (∀ y w, ‖g y - g w‖ ≤ L * ‖y - w‖) ∧ (∀ y, f 0 ≤ f y) ∧ f 0 < f 1 ∧
    ∃ x : ℕ → ℝ, x 0 = 1 ∧
      (∀ k, x k = x 0 - (1 / L) • ∑ i ∈ Finset.range k, rgpTable i k • g (x i)) ∧
      ∀ N : ℕ, 0 < N → performance rgpTable L b N =
        ENNReal.ofReal (‖g (x N)‖^2 / (L * (f (x 0) - f 0))) := by sorry
theorem rgp_attainment (L : ℝ) (hL : 0 < L) (b : Bool) :
    Tendsto (scaled rgpTable L b) atTop (𝓝 (ENNReal.ofReal (1/2))) ∧
    (⨅ β : ℕ → ℕ → ℝ, limsup (scaled β L b) atTop) = ENNReal.ofReal (1/2) := by sorry

theorem finite_acceleration (L : ℝ) (hL : 0 < L) : HasEndpoints L 4 2 := by sorry
theorem transfer_best (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (h : HasEndpoints L C p) :
    ∃ (β : ℕ → ℕ → ℝ) (sel : ℕ → ℕ), (∀ n, sel n ≤ n) ∧
      ∀ n : ℕ, 0 < n → bestPerformance β L n ≤ performance β L false (sel n) ∧
        performance β L false (sel n) ≤ ENNReal.ofReal (C * (4:ℝ)^p / ((n:ℝ)+1)^p) := by sorry

theorem transfer_fixed (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (h : HasEndpoints L C p) (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = r ∧
      limsup (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^p) * performance β L false n)
        (atTop ⊓ Filter.principal S) ≤ ENNReal.ofReal (C * (2:ℝ)^p * ((1+r)/(1-r))^p) := by sorry

theorem transfer_one (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (h : HasEndpoints L C p) (ω : ℕ → ℝ) (hm : Monotone ω)
    (hw : ∀ n, 1 ≤ ω n) (ht : Tendsto ω atTop atTop) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = 1 ∧
      ∀ n ∈ S, 0 < n ∧ performance β L false n ≤ ENNReal.ofReal (ω n / (n:ℝ)^p) := by sorry

theorem density_one (L : ℝ) (hL : 0 < L) (ω : ℕ → ℝ) (hm : Monotone ω)
    (hw : ∀ n, 1 ≤ ω n) (ht : Tendsto ω atTop atTop) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = 1 ∧
      ∀ n ∈ S, 0 < n ∧ performance β L false n ≤ ENNReal.ofReal (ω n / (n:ℝ)^2) := by sorry

theorem best_so_far (L : ℝ) (hL : 0 < L) :
    ∃ (β : ℕ → ℕ → ℝ) (sel : ℕ → ℕ), (∀ n, sel n ≤ n) ∧
      ∀ n : ℕ, 0 < n → bestPerformance β L n ≤ performance β L false (sel n) ∧
        performance β L false (sel n) ≤ ENNReal.ofReal (64 / ((n:ℝ)+1)^2) := by sorry

theorem sparse_acceleration (L : ℝ) (hL : 0 < L) :
    (∃ β : ℕ → ℕ → ℝ,
      (∀ j : ℕ, let n : ℕ := 2^(j+1) - 1;
        performance β L false n ≤ ENNReal.ofReal (16 / ((n:ℝ)+3)^2)) ∧
      liminf (scaled β L false) atTop = 0 ∧ limsup (scaled β L false) atTop = ⊤) ∧
    (⨅ β : ℕ → ℕ → ℝ, liminf (scaled β L false) atTop) = 0 := by sorry

theorem logarithmic_restarts (L : ℝ) (hL : 0 < L) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = 1 ∧
      (∀ n ∈ S, 0 < n ∧ record β n = record β (n-1) ∧
        performance β L false n ≤ ENNReal.ofReal ((1 + Real.log n) / (n:ℝ)^2)) ∧
      Tendsto (scaled β L false) (atTop ⊓ Filter.principal S) (𝓝 0) ∧
      (∀ k : ℕ, ENNReal.ofReal (1/2) ≤ performance β L false (2^k)) ∧
      Tendsto (fun k : ℕ => scaled β L false (2^k)) atTop (𝓝 ⊤) := by sorry

theorem slope_bound (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (a : ℝ) (ha : 0 < a)
    (hB : Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 a))
    (hΔ : Tendsto (fun n => record β (n+1) - record β n) atTop (𝓝 a)) :
    let M := max (1/a) ((a-1)^2/a)
    1/2 ≤ M ∧ (M = 1/2 ↔ a = 2) ∧ ENNReal.ofReal M ≤ liminf (scaled β L b) atTop := by sorry
theorem zero_slope (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (hB : Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 0)) :
    Tendsto (scaled β L b) atTop (𝓝 ⊤) := by sorry
theorem small_record (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (h : ∀ a : ℝ, 2 < a → ∀ᶠ n : ℕ in atTop, record β n / n ≤ a) :
    ENNReal.ofReal (1/2) ≤ liminf (scaled β L b) atTop := by sorry

theorem gd_records (h : ℕ → ℝ) (hp : ∀ i, 0 < h i) :
    let β := fun i (_ : ℕ) => h i
    (∀ n, record β n = ∑ i ∈ Finset.range n, h i) ∧
    (∀ n, record β (n+1) - record β n = h n) ∧
    ∀ a : ℝ, Tendsto h atTop (𝓝 a) → Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 a) := by sorry
theorem gd_concentration (h : ℕ → ℝ) (hp : ∀ i, 0 < h i) (L : ℝ) (hL : 0 < L)
    (b : Bool) (ho : limsup (scaled (fun i _ => h i) L b) atTop = ENNReal.ofReal (1/2))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (((Finset.range n).filter fun i => ε ≤ |h i - 2|).card : ℝ) / n)
      atTop (𝓝 0) := by sorry

theorem heavy_ball_records (β : ℕ → ℕ → ℝ) (α μ : ℝ) (ha : 0 < α) (hm : |μ| < 1)
    (hr : ∀ᶠ n in atTop, ∀ i < n+2, β i (n+2) =
      (if i < n+1 then (1+μ)*β i (n+1) else 0) -
      (if i < n then μ*β i n else 0) + (if i = n+1 then α else 0)) :
    (∀ᶠ n in atTop, record β n = ∑ i ∈ Finset.range n, β i n) ∧
    Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 (α/(1-μ))) ∧
    Tendsto (fun n => record β (n+1) - record β n) atTop (𝓝 (α/(1-μ))) := by sorry
theorem one_step (L : ℝ) (hL : 0 < L) (b : Bool) :
    (∀ β, ENNReal.ofReal (1/2) ≤ performance β L b 1) ∧
    performance rgpTable L b 1 = ENNReal.ofReal (1/2) := by sorry
theorem displacement (β : ℕ → ℕ → ℝ) (L C p : ℝ) (hL : 0 < L) (hC : 0 < C)
    (hp : 0 < p) (b : Bool) (m : ℕ) (hm : 0 < m)
    (h : performance β L b m ≤ ENNReal.ofReal (C / ((m:ℝ)+1)^p)) :
    ((m:ℝ)+1)^p / C - 1/2 ≤ record β m := by sorry
theorem rgp_identities :
    (∀ n, 2 * ∏ i ∈ Finset.range n, (1 - rgpStep (i+1))^2 = 2 - rgpStep n) ∧
    Tendsto (fun n : ℕ => (1/2 + ∑ i ∈ Finset.range n, rgpStep (i+1)) / n) atTop (𝓝 2) ∧
    Tendsto (fun n : ℕ => (n:ℝ) * (2 - rgpStep n)) atTop (𝓝 (1/2)) := by sorry

open OG
theorem ogmg_iff (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (m : ℕ) (L : ℝ) (_hL : 0 < L) (r : ℝ≥0∞) :
    realizes E (table (m+1)) L (m+1) r ↔
    ∃ (f : E → ℝ) (g : E → E) (z : E) (x y : ℕ → E),
      ConvexOn ℝ Set.univ f ∧ (∀ w, HasGradientAt f (g w) w) ∧
      (∀ w v, ‖g w - g v‖ ≤ L * ‖w-v‖) ∧ (∀ w, f z ≤ f w) ∧ f z < f (x 0) ∧
      Updates m L g x y ∧ r = ENNReal.ofReal (‖g (x (m+1))‖^2 / (L*(f (x 0)-f z))) := by sorry

theorem ogmg_rate (L : ℝ) (hL : 0 < L) (m : ℕ) :
    performance (table (m+1)) L false (m+1) ≤ ENNReal.ofReal (2 / first m ^ 2) ∧
    performance (table (m+1)) L false (m+1) ≤ ENNReal.ofReal (4 / ((m:ℝ)+2)^2) := by sorry

theorem ogmg_sparse (L : ℝ) (hL : 0 < L) :
    (∃ β : ℕ → ℕ → ℝ,
      β = dyadic ∧ (∀ j : ℕ, let n : ℕ := 2^(j+1) - 1;
        performance β L false n ≤ ENNReal.ofReal (16 / ((n:ℝ)+3)^2)) ∧
      liminf (scaled β L false) atTop = 0 ∧ limsup (scaled β L false) atTop = ⊤) ∧
    (⨅ β : ℕ → ℕ → ℝ, liminf (scaled β L false) atTop) = 0 := by sorry

theorem ogmg_best (L : ℝ) (hL : 0 < L) :
    ∃ sel : ℕ → ℕ, (∀ n, sel n ≤ n) ∧
      ∀ n : ℕ, 0 < n → bestPerformance dyadic L n ≤ performance dyadic L false (sel n) ∧
        performance dyadic L false (sel n) ≤ ENNReal.ofReal (64 / ((n:ℝ)+1)^2) := by sorry

theorem ogmg_fixed (L r : ℝ) (hL : 0 < L) (hr : 0 < r) (hr' : r < 1) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), β = blocks (fun k => ⌈(1-r)/(1+r) * 2^k⌉₊) ∧ lowerDensity S = r ∧
      limsup (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^2) * performance β L false n)
        (atTop ⊓ Filter.principal S) ≤ ENNReal.ofReal (16 * ((1+r)/(1-r))^2) := by sorry

theorem ogmg_spikes (L : ℝ) (hL : 0 < L) (ω : ℕ → ℝ) (hm : Monotone ω)
    (hw : ∀ n, 1 ≤ ω n) (ht : Tendsto ω atTop atTop) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), β = blocks (lengths 4 2 ω) ∧ lowerDensity S = 1 ∧
      (∀ n ∈ S, 0 < n ∧ record β n = record β (n-1) ∧
        performance β L false n ≤ ENNReal.ofReal (ω n / (n:ℝ)^2)) ∧
      (∀ k : ℕ, ENNReal.ofReal (1/2) ≤ performance β L false (2^k)) ∧
      Tendsto (fun k : ℕ => scaled β L false (2^k)) atTop (𝓝 ⊤) := by sorry

theorem ogmg_log (L : ℝ) (hL : 0 < L) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), β = blocks (lengths 4 2 (fun n => 1 + Real.log n)) ∧ lowerDensity S = 1 ∧
      (∀ n ∈ S, 0 < n ∧ record β n = record β (n-1) ∧
        performance β L false n ≤ ENNReal.ofReal ((1 + Real.log n) / (n:ℝ)^2)) ∧
      Tendsto (scaled β L false) (atTop ⊓ Filter.principal S) (𝓝 0) ∧
      (∀ k : ℕ, ENNReal.ofReal (1/2) ≤ performance β L false (2^k)) ∧
      Tendsto (fun k : ℕ => scaled β L false (2^k)) atTop (𝓝 ⊤) := by sorry

theorem separation (L : ℝ) (hL : 0 < L) (b : Bool) :
    (¬ ∀ β, Regular β → FiniteCap β L b) ∧
    (¬ ∀ β, FiniteCap β L b → Regular β) ∧
    (∃ β, ¬ Regular β ∧ limsup (scaled β L b) atTop = ENNReal.ofReal (1/2) ∧
      liminf (scaled β L b) atTop = ENNReal.ofReal (1/2)) ∧
    (∃ β, Regular β ∧ limsup (scaled β L b) atTop = ENNReal.ofReal 1 ∧
      ENNReal.ofReal (1 / root 1) < ENNReal.ofReal (1/2) ∧
      ENNReal.ofReal (1/2) ≤ liminf (scaled β L b) atTop) := by sorry

theorem chained_selector :
    ∃ (β : ℕ → ℕ → ℝ) (sel : ℕ → ℕ), (∀ n, sel n ≤ n) ∧
      ∀ L : ℝ, 0 < L → ∀ n : ℕ, 0 < n →
        bestPerformance β L n ≤ performance β L false (sel n) ∧
        performance β L false (sel n) ≤ ENNReal.ofReal (36 / ((n:ℝ)+1)^2) := by sorry
end AccelerationGradientNorm
end
