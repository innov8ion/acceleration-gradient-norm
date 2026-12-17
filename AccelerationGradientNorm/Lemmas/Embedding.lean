module

public import AccelerationGradientNorm.Lemmas.Limits

public section
noncomputable section
open Filter
open scoped ENNReal Topology
namespace AccelerationGradientNorm

private theorem select_realization {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {β : ℕ → ℕ → ℝ} {L : ℝ} {n j : ℕ} {r : ℝ≥0∞}
    (hj : j ≤ n) (h : realizesBest E β L n r) :
    ∃ s, r ≤ s ∧ realizes E β L j s := by
  obtain ⟨f, g, z, x, hc, hg, hl, hz, hgap, hx, rfl⟩ := h
  exact ⟨_, Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)),
    f, g, z, x, hc, hg, hl, hz, hgap, fun i hi => hx i (hi.trans hj), rfl⟩

theorem best_le_selected (β : ℕ → ℕ → ℝ) (L : ℝ) (n j : ℕ) (hj : j ≤ n) :
    bestPerformance β L n ≤ performance β L false j := by
  apply sSup_le
  intro r hr
  rcases hr with h | ⟨d, hd, h⟩
  · obtain ⟨s, hs, hreal⟩ := select_realization hj h
    refine hs.trans (le_sSup ?_)
    exact Or.inl hreal
  · obtain ⟨s, hs, hreal⟩ := select_realization hj h
    refine hs.trans (le_sSup ?_)
    exact Or.inr ⟨rfl, d, hd, hreal⟩

/-- For P ≥ 1, embed local row `t + 1` at a horizon at least `P + t`. The initial gradient
stays in column zero, and the other local gradients start at column `P`. -/
private def epochRow (a : ℕ → ℕ → ℝ) (P t i : ℕ) : ℝ :=
  if i = 0 then a 0 (t + 1)
  else if P ≤ i ∧ i < P + t then a (i - P + 1) (t + 1) else 0

private def localIndex (P i : ℕ) : ℕ :=
  if i = 0 then 0 else P + (i - 1)

private theorem epoch_sum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ℕ → ℕ → ℝ) (v : ℕ → E) {P t n : ℕ} (hP : 0 < P) (ht : P + t ≤ n) :
    ∑ i ∈ Finset.range n, epochRow a P t i • v i =
      ∑ i ∈ Finset.range (t + 1), a i (t + 1) • v (localIndex P i) := by
  have hcut : ∑ i ∈ Finset.range (P + t), epochRow a P t i • v i =
      ∑ i ∈ Finset.range n, epochRow a P t i • v i := by
    apply Finset.sum_subset (Finset.range_mono ht)
    intro i _ hi
    rw [Finset.mem_range] at hi
    simp [epochRow, show i ≠ 0 by omega, hi]
  rw [← hcut, Finset.sum_range_add, Finset.sum_range_succ', add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    simp [epochRow, localIndex, hP.ne', hi]
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hP)]
    · simp [epochRow, localIndex]
    · intro i hi hi0
      simp [epochRow, hi0, Nat.not_le.mpr (Finset.mem_range.mp hi)]

/-- Dyadic row selection with the local index capped at the last block row for m k ≥ 1. -/
private def epochTable (a : ℕ → ℕ → ℕ → ℝ) (m : ℕ → ℕ) (i n : ℕ) : ℝ :=
  let k := Nat.log 2 n
  epochRow (a k) (2^k) (min (n - 2^k) (m k - 1)) i

private theorem epoch_realization {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {a : ℕ → ℕ → ℕ → ℝ} {m : ℕ → ℕ} {L : ℝ} {k n : ℕ} {r : ℝ≥0∞}
    (hm : 1 ≤ m k) (hn : 2^k + (m k - 1) ≤ n) (hn' : n < 2^(k+1))
    (h : realizes E (epochTable a m) L n r) :
    realizes E (a k) L (m k) r := by
  obtain ⟨f, g, z, x, hc, hg, hl, hz, hgap, hx, hr⟩ := h
  let y := fun i => x (localIndex (2^k) i)
  have hstep (q t : ℕ) (hlo : 2^k ≤ q) (hhi : q ≤ n)
      (ht : min (q - 2^k) (m k - 1) = t) :
      x q = y 0 - (1 / L) • ∑ i ∈ Finset.range (t + 1), a k i (t + 1) • g (y i) := by
    have hlog := Nat.log_eq_of_pow_le_of_lt_pow hlo (hhi.trans_lt hn')
    have hqt : 2^k + t ≤ q := by omega
    have hrow : ∀ i, epochTable a m i q = epochRow (a k) (2^k) t i := by
      intro i
      simp only [epochTable, hlog, ht]
    rw [hx q hhi]
    simp only [hrow]
    rw [epoch_sum (a k) (fun i => g (x i)) (by positivity) hqt]
    rfl
  have hy : ∀ i ≤ m k, y i = y 0 - (1 / L) •
      ∑ j ∈ Finset.range i, a k j i • g (y j) := by
    intro i hi
    cases i with
    | zero => simp
    | succ t =>
      exact hstep (2^k + t) t (by omega) (by omega) (by omega)
  have hend : x n = y (m k) := by
    have hlast := hstep n (m k - 1) (by omega) le_rfl (by omega)
    rw [Nat.sub_add_cancel hm] at hlast
    exact hlast.trans (hy _ le_rfl).symm
  refine ⟨f, g, z, y, hc, hg, hl, hz, hgap, hy, ?_⟩
  rw [hend] at hr
  exact hr

theorem embed_epochs (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (h : HasEndpoints L C p) (m : ℕ → ℕ) (hm : ∀ k, 1 ≤ m k ∧ m k ≤ 2^k) :
    ∃ β : ℕ → ℕ → ℝ, ∀ k n : ℕ, 2^k + (m k - 1) ≤ n → n < 2^(k+1) →
      performance β L false n ≤ ENNReal.ofReal (C / ((m k : ℝ) + 1)^p) := by
  -- These are the sign assumptions of Theorem 11. Row copying alone preserves the ratio exactly.
  have _ := And.intro hL (And.intro hC hp)
  choose a ha using fun k => h (m k) (hm k).1
  refine ⟨epochTable a m, ?_⟩
  intro k n hn hn'
  refine le_trans ?_ (ha k)
  apply sSup_le_sSup
  intro r hr
  rcases hr with hreal | ⟨_, d, hd, hreal⟩
  · exact Or.inl (epoch_realization (hm k).1 hn hn' hreal)
  · exact Or.inr ⟨rfl, d, hd, epoch_realization (hm k).1 hn hn' hreal⟩

end AccelerationGradientNorm
end
