module

public import AccelerationGradientNorm.Lemmas.Applications

public section
noncomputable section
open Filter
open scoped ENNReal Topology
namespace AccelerationGradientNorm

/-- Theorem 6 for L > 0 with performance at least 1/2 at every 2^k for each admissible weight. -/
theorem density_spikes (L : ℝ) (hL : 0 < L) (ω : ℕ → ℝ) (hm : Monotone ω)
    (hw : ∀ n, 1 ≤ ω n) (ht : Tendsto ω atTop atTop) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = 1 ∧
      (∀ n ∈ S, 0 < n ∧ record β n = record β (n-1) ∧
        performance β L false n ≤ ENNReal.ofReal (ω n / (n:ℝ)^2)) ∧
      (∀ k : ℕ, ENNReal.ofReal (1/2) ≤ performance β L false (2^k)) ∧
      Tendsto (fun k : ℕ => scaled β L false (2^k)) atTop (𝓝 ⊤) := by
  obtain ⟨β,S,_,hs⟩ := OG.density_spikes L hL ω hm hw ht
  exact ⟨β,S,hs⟩

theorem fixed_acceleration (L r : ℝ) (hL : 0 < L) (hr : 0 < r) (hr' : r < 1) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = r ∧
      limsup (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^2) * performance β L false n)
        (atTop ⊓ Filter.principal S) ≤ ENNReal.ofReal (16 * ((1+r)/(1-r))^2) := by
  obtain ⟨β,S,_,hs⟩ := OG.fixed_acceleration L r hL hr hr'
  exact ⟨β,S,hs⟩

theorem logarithmic_restarts_proof (L : ℝ) (hL : 0 < L) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = 1 ∧
      (∀ n ∈ S, 0 < n ∧ record β n = record β (n-1) ∧
        performance β L false n ≤ ENNReal.ofReal ((1 + Real.log n) / (n:ℝ)^2)) ∧
      Tendsto (scaled β L false) (atTop ⊓ Filter.principal S) (𝓝 0) ∧
      (∀ k : ℕ, ENNReal.ofReal (1/2) ≤ performance β L false (2^k)) ∧
      Tendsto (fun k : ℕ => scaled β L false (2^k)) atTop (𝓝 ⊤) := by
  obtain ⟨β,S,_,hs⟩ := OG.logarithmic_restarts_proof L hL
  exact ⟨β,S,hs⟩

/-- Unit steps, with momentum 1/2 on the second step of each pair only. -/
@[expose] def pairTable (i n : ℕ) : ℝ :=
  if i + 1 = n then 1 else if i % 2 = 0 then 3/2 else 1

/-- Appendix B. Resetting momentum every two steps can preserve the average
record slope while preventing convergence of the record increments. -/
theorem periodic_restart :
    (∀ k : ℕ, (∀ i < 2*k, pairTable i (2*k+1) = pairTable i (2*k)) ∧
      pairTable (2*k) (2*k+1) = 1 ∧
      (∀ i < 2*k+1, pairTable i (2*k+2) =
        pairTable i (2*k+1) + (if i = 2*k then 1/2 else 0)) ∧
      pairTable (2*k+1) (2*k+2) = 1) ∧
    Tendsto (fun n : ℕ => record pairTable n / n) atTop (𝓝 (5/4)) ∧
    (∀ n : ℕ, record pairTable (n+1) - record pairTable n =
      if n % 2 = 0 then 1 else 3/2) ∧
    ¬ ∃ a : ℝ, Tendsto (fun n => record pairTable (n+1) - record pairTable n) atTop (𝓝 a) := by
  let s (n : ℕ) := ∑ i ∈ Finset.range n, pairTable i n
  have fresh (n i : ℕ) (hn : n % 2 = 0) (hi : i < n) :
      pairTable i (n+1) = pairTable i n := by
    unfold pairTable
    split_ifs <;> first | rfl | omega
  have second (n i : ℕ) (hn : n % 2 ≠ 0) (hi : i < n) :
      pairTable i (n+1) = pairTable i n + (if i = n-1 then 1/2 else 0) := by
    unfold pairTable
    split_ifs <;> first | norm_num; done | omega
  have inc (n : ℕ) : s (n+1) = s n + (if n % 2 = 0 then 1 else 3/2) := by
    unfold s
    rw [Finset.sum_range_succ, show pairTable n (n+1) = 1 by simp [pairTable]]
    split
    · next h =>
        congr 1
        exact Finset.sum_congr rfl fun i hi => fresh n i h (Finset.mem_range.mp hi)
    · next h =>
        rw [Finset.sum_congr rfl (fun i hi => second n i h (Finset.mem_range.mp hi)),
          Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega))]
        ring
  have mono : Monotone s := monotone_nat_of_le_succ fun n => by
    rw [inc]; split <;> linarith
  have rec_eq (n : ℕ) : record pairTable n = s n := by
    refine le_antisymm (Finset.sup'_le _ _ ?_)
      (Finset.le_sup' s (Finset.mem_range.mpr (by omega)))
    intro i hi
    exact mono (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have eq (n : ℕ) : s n = 5/4 * n - (if n % 2 = 0 then 0 else 1/4) := by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      rw [inc, ih, Nat.cast_succ]
      split_ifs <;> first | ring1 | omega
  simp only [rec_eq]
  refine ⟨?_,?_,fun n => by rw [inc]; ring,?_⟩
  · intro k
    refine ⟨fun i hi => fresh _ _ (by omega) hi,by simp [pairTable],?_,by simp [pairTable]⟩
    intro i hi
    exact second (2*k+1) i (by omega) hi
  · have ht := (tendsto_const_nhds (x := (5/4:ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (1/4:ℝ))
    rw [sub_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [eq, le_div_iff₀ (by positivity : (0:ℝ) < n), sub_mul, div_mul_cancel₀ _ (by positivity)]
      split <;> linarith
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [eq, div_le_iff₀ (by positivity : (0:ℝ) < n)]
      split <;> linarith
  · rintro ⟨a,ha⟩
    have lim (d : ℕ) : a = if d % 2 = 0 then 1 else 3/2 := by
      have ht : Tendsto (fun k : ℕ => 2*k+d) atTop atTop :=
        tendsto_atTop_mono (fun k => by dsimp; omega) tendsto_id
      refine tendsto_nhds_unique (ha.comp ht) (tendsto_const_nhds.congr' ?_)
      filter_upwards with k
      simp only [Function.comp_apply, inc (2*k+d)]
      rw [show (2*k+d)%2 = d%2 by omega]
      ring
    have h := (lim 0).symm.trans (lim 1)
    norm_num at h

end AccelerationGradientNorm
end
