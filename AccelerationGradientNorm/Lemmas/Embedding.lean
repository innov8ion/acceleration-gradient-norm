module

public import AccelerationGradientNorm.Lemmas.Limits

public section
noncomputable section
open Filter
open scoped ENNReal Topology
namespace AccelerationGradientNorm

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Existence of a trajectory for any table, map and prescribed starting point. -/
theorem trajectory_exists (β : ℕ → ℕ → ℝ) (g : E → E) (u : E) (L : ℝ) :
    ∃ x : ℕ → E, x 0 = u ∧ ∀ n, x n =
      u - (1/L) • ∑ i ∈ Finset.range n, β i n • g (x i) := by
  let F (n : ℕ) (prev : ∀ i, i < n → E) :=
    u - (1/L) • ∑ i ∈ Finset.range n, β i n • g (if h : i < n then prev i h else u)
  let x (n : ℕ) := Nat.strongRecOn (motive := fun _ => E) n F
  have hx (n : ℕ) : x n = u - (1/L) • ∑ i ∈ Finset.range n, β i n • g (x i) := by
    conv => lhs; unfold x; rw [Nat.strongRecOn_eq]
    unfold F
    congr 2
    exact Finset.sum_congr rfl fun i hi => by rw [dite_eq_left (Finset.mem_range.mp hi)]
  exact ⟨x, by simpa using hx 0, hx⟩

/-- Copy row t to any position after its inputs, assigning zero to unused columns. -/
def placedRow (a : ℕ → ℕ → ℝ) (p : ℕ → ℕ) (t i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range t with p j = i, a j t

/-- A placed row has exactly the local weighted sum once all inputs are available. -/
theorem placement_sum (a : ℕ → ℕ → ℝ) (p : ℕ → ℕ) (t q : ℕ)
    (hq : ∀ j < t, p j < q) (v : ℕ → E) :
    ∑ i ∈ Finset.range q, placedRow a p t i • v i =
      ∑ j ∈ Finset.range t, a j t • v (p j) := by
  have hm : ∀ j ∈ Finset.range t, p j ∈ Finset.range q :=
    fun j hj => Finset.mem_range.mpr (hq _ (Finset.mem_range.mp hj))
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun j => a j t • v (p j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [placedRow, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]

/-- A strictly increasing placement starting at zero preserves a finite run under the copied rows.
The last row may be copied again at a later position. -/
theorem place_run (a β : ℕ → ℕ → ℝ) (p : ℕ → ℕ) (hp : StrictMono p) (h0 : p 0 = 0)
    (m : ℕ) (rows : ∀ t ≤ m, ∀ i < p t, β i (p t) = placedRow a p t i)
    (g : E → E) (x y : ℕ → E) (L : ℝ) (start : x 0 = y 0)
    (hx : ∀ n, x n = x 0 - (1/L) • ∑ i ∈ Finset.range n, β i n • g (x i))
    (hy : ∀ t ≤ m, y t = y 0 - (1/L) • ∑ i ∈ Finset.range t, a i t • g (y i)) :
    (∀ t ≤ m, x (p t) = y t) ∧
    ∀ q, p m ≤ q → (∀ i < q, β i q = placedRow a p m i) → x q = y m := by
  have copy (t q : ℕ) (ht : t ≤ m) (hq : p t ≤ q)
      (hr : ∀ i < q, β i q = placedRow a p t i)
      (prev : ∀ j < t, x (p j) = y j) : x q = y t := by
    rw [hx q, hy t ht, start]
    have he := placement_sum a p t q (fun j hj => (hp hj).trans_le hq) (fun i => g (x i))
    congr 2
    refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) (he.trans ?_)
    · rw [hr _ (Finset.mem_range.mp hi)]
    · exact Finset.sum_congr rfl fun j hj => by rw [prev _ (Finset.mem_range.mp hj)]
  have H (t : ℕ) (ht : t ≤ m) : x (p t) = y t := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_cases hz : t = 0
      · simpa [hz,h0] using start
      exact copy t _ ht le_rfl (rows t ht) fun j hj => ih j hj (hj.le.trans ht)
  exact ⟨H, fun q hq hr => copy m q le_rfl hq hr fun j hj => H j hj.le⟩
end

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

open OG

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

/-- At a fresh restart, arbitrary earlier positions do not restrict the one-step instance. -/
private theorem restart_realization {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a : ℕ → ℕ → ℕ → ℝ) (m : ℕ → ℕ) (L : ℝ) (k : ℕ) {r : ℝ≥0∞}
    (h : realizes E (a k) L 1 r) : realizes E (epochTable a m) L (2^k) r := by
  obtain ⟨f,g,z,y,hc,hg,hl,hz,hgap,hy,hr⟩ := h
  obtain ⟨x,h0,hx⟩ := trajectory_exists (epochTable a m) g (y 0) L
  have hend : x (2^k) = y 1 := by
    rw [hx, hy 1 le_rfl]
    have he := epoch_sum (a k) (fun i => g (x i)) (P := 2^k) (t := 0) (n := 2^k)
      (by positivity) (by omega)
    simp only [epochTable, Nat.log_pow (by decide : 1 < 2), Nat.sub_self, min_eq_left (Nat.zero_le _)]
    rw [he]
    simp [localIndex,h0]
  exact ⟨f,g,z,x,hc,hg,hl,hz,by rwa [h0],fun i _ => by rw [h0]; exact hx i,
    by rwa [hend,h0]⟩

/-- After the first endpoint the repeated row gives the same row sum and leaves the record
unchanged. -/
private theorem epoch_stall (a : ℕ → ℕ → ℕ → ℝ) (m : ℕ → ℕ) (k n : ℕ)
    (hm : 1 ≤ m k) (lo : 2^k + m k ≤ n) (hi : n < 2^(k+1)) :
    record (epochTable a m) n = record (epochTable a m) (n-1) := by
  have hn : 0 < n := by omega
  let β := epochTable a m
  have eq (q : ℕ) (hq : 2^k + (m k - 1) ≤ q) (hu : q < 2^(k+1)) :
      ∑ i ∈ Finset.range q, β i q =
        ∑ i ∈ Finset.range (m k - 1 + 1), a k i (m k - 1 + 1) := by
    have hlog : Nat.log 2 q = k := Nat.log_eq_of_pow_le_of_lt_pow (by omega) hu
    have hs := epoch_sum (a k) (fun _ => (1 : ℝ)) (by positivity : 0 < (2:ℕ)^k) hq
    simpa [β,epochTable,hlog,min_eq_right (show m k - 1 ≤ q - 2^k by omega)] using hs
  refine le_antisymm ?_ (rows_mono _ (Nat.sub_le _ _))
  apply Finset.sup'_le
  intro i hi'
  have hi'' := Finset.mem_range.mp hi'
  rcases (show i ≤ n by omega).eq_or_lt with rfl | h
  · change (∑ j ∈ Finset.range i, β j i) ≤ record β (i-1)
    rw [eq i (by omega) hi, ← eq (i-1) (by omega) (by omega)]
    exact Finset.le_sup' (fun t => ∑ j ∈ Finset.range t, β j t) (Finset.mem_range.mpr (by omega))
  · exact Finset.le_sup' (fun t => ∑ j ∈ Finset.range t, β j t) (Finset.mem_range.mpr (by omega))

-- Keep the finite method explicit until the last step of each transfer.
namespace Schedule

@[expose] def rows (A : ℕ → ℕ → ℕ → ℝ) (m : ℕ → ℕ) :=
  epochTable (fun k => A (m k)) m

@[expose] def Rate (A : ℕ → ℕ → ℕ → ℝ) (L C p : ℝ) := ∀ n : ℕ, 0 < n →
  performance (A n) L false n ≤ ENNReal.ofReal (C / ((n:ℝ)+1)^p)

theorem pick {L C p : ℝ} (h : HasEndpoints L C p) : ∃ A, Rate A L C p := by
  choose! A ha using h
  exact ⟨A, ha⟩

/- Dyadic embedding with the endpoint bound, one-step comparison and exact record identity. -/
set_option maxHeartbeats 450000 in
theorem explicit_restarts (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (A₀ : ℕ → ℕ → ℕ → ℝ) (h : Rate A₀ L C p) (m : ℕ → ℕ) (hm : ∀ k, 1 ≤ m k ∧ m k ≤ 2^k) :
    ∃ β : ℕ → ℕ → ℝ, β = rows A₀ m ∧
      (∀ k : ℕ, ∃ a : ℕ → ℕ → ℝ, performance a L false 1 ≤ performance β L false (2^k)) ∧
      (∀ k n : ℕ, 2^k + m k ≤ n → n < 2^(k+1) → record β n = record β (n-1)) ∧
      ∀ k n : ℕ, 2^k + (m k - 1) ≤ n → n < 2^(k+1) →
      performance β L false n ≤ ENNReal.ofReal (C / ((m k : ℝ) + 1)^p) := by
  -- These are the sign assumptions of Theorem 11. Row copying alone preserves the ratio exactly.
  have _ := And.intro hL (And.intro hC hp)
  let a (k : ℕ) := A₀ (m k)
  have ha (k : ℕ) := h (m k) (hm k).1
  refine ⟨epochTable a m, rfl, ?_, fun k n => epoch_stall a m k n (hm k).1, ?_⟩
  · intro k
    refine ⟨a k, sSup_le_sSup ?_⟩
    rintro r (hr | ⟨_,d,hd,hr⟩)
    · exact Or.inl (restart_realization a m L k hr)
    · exact Or.inr ⟨rfl,d,hd,restart_realization a m L k hr⟩
  intro k n hn hn'
  refine le_trans ?_ (ha k)
  apply sSup_le_sSup
  intro r hr
  rcases hr with hreal | ⟨_, d, hd, hreal⟩
  · exact Or.inl (epoch_realization (a := a) (m := m) (k := k) (n := n) (hm k).1 hn hn' hreal)
  · exact Or.inr ⟨rfl, d, hd, epoch_realization (a := a) (m := m) (k := k) (n := n) (hm k).1 hn hn' hreal⟩

theorem explicit_epochs (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (A₀ : ℕ → ℕ → ℕ → ℝ) (h : Rate A₀ L C p) (m : ℕ → ℕ) (hm : ∀ k, 1 ≤ m k ∧ m k ≤ 2^k) :
    ∃ β : ℕ → ℕ → ℝ, β = rows A₀ m ∧ ∀ k n : ℕ, 2^k + (m k - 1) ≤ n → n < 2^(k+1) →
      performance β L false n ≤ ENNReal.ofReal (C / ((m k : ℝ) + 1)^p) := by
  obtain ⟨β,eq,_,_,hβ⟩ := explicit_restarts L C p hL hC hp A₀ h m hm
  exact ⟨β,eq,hβ⟩

end Schedule

/-- Dyadic embedding with the endpoint bound, one-step comparison and exact record identity. -/
theorem embed_restarts (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (h : HasEndpoints L C p) (m : ℕ → ℕ) (hm : ∀ k, 1 ≤ m k ∧ m k ≤ 2^k) :
    ∃ β : ℕ → ℕ → ℝ,
      (∀ k : ℕ, ∃ a : ℕ → ℕ → ℝ, performance a L false 1 ≤ performance β L false (2^k)) ∧
      (∀ k n : ℕ, 2^k + m k ≤ n → n < 2^(k+1) → record β n = record β (n-1)) ∧
      ∀ k n : ℕ, 2^k + (m k - 1) ≤ n → n < 2^(k+1) →
      performance β L false n ≤ ENNReal.ofReal (C / ((m k : ℝ) + 1)^p) := by
  obtain ⟨A,ha⟩ := Schedule.pick h
  obtain ⟨β,_,hb⟩ := Schedule.explicit_restarts L C p hL hC hp A ha m hm
  exact ⟨β,hb⟩

theorem embed_epochs (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (h : HasEndpoints L C p) (m : ℕ → ℕ) (hm : ∀ k, 1 ≤ m k ∧ m k ≤ 2^k) :
    ∃ β : ℕ → ℕ → ℝ, ∀ k n : ℕ, 2^k + (m k - 1) ≤ n → n < 2^(k+1) →
      performance β L false n ≤ ENNReal.ofReal (C / ((m k : ℝ) + 1)^p) := by
  obtain ⟨β,_,_,hβ⟩ := embed_restarts L C p hL hC hp h m hm
  exact ⟨β,hβ⟩

end AccelerationGradientNorm
end
