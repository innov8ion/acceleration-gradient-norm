module

public import AccelerationGradientNorm

public section
open Filter
open scoped ENNReal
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

end AccelerationGradientNorm
