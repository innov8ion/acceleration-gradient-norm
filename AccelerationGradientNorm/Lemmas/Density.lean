module

public import AccelerationGradientNorm.Lemmas.Limits

public section
noncomputable section
open Filter
open scoped ENNReal Topology
namespace AccelerationGradientNorm

@[expose] def goodEpochs (m : ℕ → ℕ) : Set ℕ :=
  {n | ∃ k : ℕ, 2^k + (m k - 1) ≤ n ∧ n < 2^(k+1)}

open scoped Classical in
private def hits (S : Set ℕ) : ℕ → ℕ :=
  Nat.count (fun n => n + 1 ∈ S)

/-- Within one epoch the good horizons form a suffix, including its first
horizon when the prescribed block length equals one. -/
private theorem hits_epoch (m : ℕ → ℕ) (k t : ℕ) (ht : t ≤ 2^k) :
    hits (goodEpochs m) (2^k - 1 + t) =
      hits (goodEpochs m) (2^k - 1) + (t - (m k - 1)) := by
  classical
  have hp : 0 < (2 : ℕ)^k := by positivity
  have hmem (i : ℕ) (hi : i < t) :
      2^k - 1 + i + 1 ∈ goodEpochs m ↔ m k - 1 ≤ i := by
    constructor
    · rintro ⟨j, hj, hj'⟩
      have h : j = k := by
        rcases lt_trichotomy j k with h | h | h
        · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1 ≤ k from h)
          omega
        · exact h
        · have h' := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ j from h)
          rw [pow_succ] at h'
          omega
      subst j
      omega
    · intro h
      exact ⟨k, by omega, by rw [pow_succ]; omega⟩
  unfold hits
  rw [Nat.count_add]
  congr 1
  by_cases hd : t ≤ m k - 1
  · rw [Nat.sub_eq_zero_of_le hd]
    exact Nat.count_iff_forall_not.mpr fun i hi => mt (hmem i hi).mp (by omega)
  · have hzero : Nat.count (fun i => 2^k - 1 + i + 1 ∈ goodEpochs m) (m k - 1) = 0 :=
      Nat.count_iff_forall_not.mpr fun i hi => mt (hmem i (by omega)).mp (by omega)
    conv => lhs; arg 2; rw [← Nat.add_sub_of_le (show m k - 1 ≤ t by omega)]
    rw [Nat.count_add, hzero, zero_add]
    exact Nat.count_iff_forall.mpr fun i hi => (hmem _ (by omega)).mpr (by omega)

private def fixedLength (ε : ℝ) (k : ℕ) : ℕ := ⌈ε * (2:ℝ)^k⌉₊

private theorem preparation_bounds {ε : ℝ} (he : 0 < ε) (he' : ε < 1) (k : ℕ) :
    fixedLength ε k - 1 ≤ 2^k ∧
    ε * 2^k - 1 ≤ ((fixedLength ε k - 1 : ℕ) : ℝ) ∧
    ((fixedLength ε k - 1 : ℕ) : ℝ) ≤ ε * 2^k := by
  unfold fixedLength
  have hp : 0 < ε * 2^k := by positivity
  have hm : 1 ≤ ⌈ε * 2^k⌉₊ := Nat.ceil_pos.mpr hp
  have hu : ⌈ε * 2^k⌉₊ ≤ 2^k := by
    rw [Nat.ceil_le]
    push_cast
    exact mul_le_of_le_one_left (by positivity) he'.le
  rw [Nat.cast_sub hm, Nat.cast_one]
  exact ⟨by omega, by linarith [Nat.le_ceil (ε * 2^k)], by linarith [Nat.ceil_lt_add_one hp.le]⟩

/-- Rounding error across completed epochs for 0 < ε < 1. -/
private theorem hits_complete {ε : ℝ} (he : 0 < ε) (he' : ε < 1) (k : ℕ) :
    (1-ε) * (2^k - 1) ≤ (hits (goodEpochs (fixedLength ε)) (2^k - 1) : ℝ) ∧
    (hits (goodEpochs (fixedLength ε)) (2^k - 1) : ℝ) ≤ (1-ε) * (2^k - 1) + k := by
  induction k with
  | zero => simp [hits]
  | succ k ih =>
    obtain ⟨hd, hl, hu⟩ := preparation_bounds he he' k
    have hp : 0 < (2:ℕ)^k := by positivity
    have heq : (2:ℕ)^(k+1) - 1 = 2^k - 1 + 2^k := by rw [pow_succ]; omega
    rw [heq, hits_epoch _ _ _ le_rfl, Nat.cast_add, Nat.cast_sub hd]
    push_cast
    rw [pow_succ]
    constructor <;> linarith

/-- Prefix lower bound for a fixed fraction 0 < ε < 1. -/
private theorem hits_lower {ε : ℝ} (he : 0 < ε) (he' : ε < 1) (n : ℕ) :
    (1-ε)/(1+ε) * n - 1 ≤ (hits (goodEpochs (fixedLength ε)) n : ℝ) := by
  let k := Nat.log 2 (n+1)
  have hp : 0 < (2:ℕ)^k := by positivity
  have hl : 2^k ≤ n+1 := Nat.pow_log_le_self _ (by omega)
  have hu : n+1 < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at hu
  let t := n - (2^k - 1)
  have ht : t ≤ 2^k := by unfold t; omega
  have hn : n = 2^k - 1 + t := by unfold t; omega
  let d := fixedLength ε k - 1
  have hd : (d : ℝ) ≤ ε * 2^k := (preparation_bounds he he' k).2.2
  have hnt : (n : ℝ) ≤ (2:ℝ)^k + d + ((t-d : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2^k + d + (t-d) by omega)
  have hcap : (n : ℝ) ≤ (1+ε) * 2^k + ((t-d : ℕ) : ℝ) := by linarith
  let r := (1-ε)/(1+ε)
  have hr : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have hr' : r ≤ 1 := (div_le_one (by linarith : 0 < 1+ε)).mpr (by linarith)
  have heq : r * (1+ε) = 1-ε := div_mul_cancel₀ _ (by linarith)
  have hbound := mul_le_mul_of_nonneg_left hcap hr
  rw [mul_add, ← mul_assoc, heq] at hbound
  have hx := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) (t-d)) hr'
  have hcount := hits_epoch (fixedLength ε) k t ht
  rw [← hn] at hcount
  rw [hcount, Nat.cast_add]
  change r * n - 1 ≤ _ + ((t-d : ℕ) : ℝ)
  linarith [(hits_complete he he' k).1]

private theorem ratio_le_one (S : Set ℕ) :
    ∀ᶠ n : ℕ in atTop, (hits S n : ℝ) / n ≤ 1 := by
  classical
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_le_one (by positivity : (0:ℝ) < n)]
  exact Nat.cast_le.mpr (Nat.count_le _)

private theorem ratio_nonneg (S : Set ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (fun n => (hits S n : ℝ) / n) :=
  isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun _ => by positivity)

/-- Omitting any bounded initial segment costs at most its length. -/
private theorem hits_subset {S T : Set ℕ} {B n : ℕ} (hn : B ≤ n)
    (h : ∀ i ≥ B, i ∈ S → i ∈ T) : hits S n ≤ B + hits T n := by
  classical
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold hits
  rw [Nat.count_add, Nat.count_add (fun i => i+1 ∈ T)]
  apply Nat.add_le_add (Nat.count_le _)
  refine le_trans (Nat.count_mono_left (q := fun i => B+i+1 ∈ T) ?_) (Nat.le_add_left _ _)
  intro i _ hi
  exact h _ (by omega) hi

private theorem density_lower {ε : ℝ} (he : 0 < ε) (he' : ε < 1)
    (S : Set ℕ) (B : ℕ) (h : ∀ i ≥ B, i ∈ goodEpochs (fixedLength ε) → i ∈ S) :
    (1-ε)/(1+ε) ≤ lowerDensity S := by
  apply le_of_forall_lt_imp_le_of_dense
  intro b hb
  apply le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ (ratio_le_one S))
  have hlim := tendsto_const_div_atTop_nhds_zero_nat ((B : ℝ)+1)
  filter_upwards [eventually_ge_atTop B, eventually_gt_atTop 0,
    hlim.eventually (gt_mem_nhds (sub_pos.mpr hb))] with n hn hn' hc
  have hp : (0 : ℝ) < n := by positivity
  rw [div_lt_iff₀ hp] at hc
  have hsub := Nat.cast_le (α := ℝ) |>.mpr (hits_subset hn h)
  rw [Nat.cast_add] at hsub
  rw [le_div_iff₀ hp]
  linarith [hits_lower he he' n]

/-- The count in Appendix E, Theorem 11(ii), for a fixed preparation fraction. -/
theorem density_fixed (ε : ℝ) (he : 0 < ε) (he' : ε < 1) :
    lowerDensity (goodEpochs (fun k => ⌈ε * (2:ℝ)^k⌉₊)) = (1-ε)/(1+ε) := by
  let S := goodEpochs (fixedLength ε)
  refine le_antisymm ?_ (density_lower he he' S 0 (fun _ _ hi => hi))
  apply liminf_le_of_le (ratio_nonneg S)
  intro b hb
  by_cases hneg : b ≤ 0
  · exact hneg.trans (div_nonneg (by linarith) (by linarith))
  rw [le_div_iff₀ (by linarith : 0 < 1+ε)]
  have hk : Tendsto (fun k : ℕ => (k:ℝ) / 2^k) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1:ℝ) < 2 by norm_num)
  have hc := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).const_div_atTop (2*b)
  have hlim : Tendsto (fun k : ℕ => 1-ε + ((k:ℝ) + 2*b)/2^k) atTop (𝓝 (1-ε)) := by
    simpa [add_div] using (tendsto_const_nhds (x := 1-ε)).add (hk.add hc)
  apply ge_of_tendsto hlim
  obtain ⟨K, hK⟩ := eventually_atTop.mp hb
  filter_upwards [eventually_ge_atTop K, eventually_gt_atTop 0] with k hk' hk0
  -- Evaluate the eventual lower bound just before the endpoint.
  let d := fixedLength ε k - 1
  let M := 2^k - 1 + d
  have hpow : k < 2^k := Nat.lt_two_pow_self
  have hm : k ≤ M := by unfold M; omega
  have hbM : b ≤ (hits S M : ℝ) / M := hK M (hk'.trans hm)
  rw [le_div_iff₀ (by exact_mod_cast hk0.trans_le hm : (0:ℝ) < M)] at hbM
  obtain ⟨hd, hl, _⟩ := preparation_bounds he he' k
  have hcount : hits S M = hits S (2^k - 1) := by
    unfold M d S
    rw [hits_epoch _ _ _ hd, Nat.sub_self, add_zero]
  rw [hcount] at hbM
  have hm' : (1+ε) * 2^k - 2 ≤ (M : ℝ) := by
    unfold M d
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ 2^k)]
    push_cast
    linarith
  have hupper : (hits S (2^k - 1) : ℝ) ≤ (1-ε) * (2^k - 1) + k :=
    (hits_complete he he' k).2
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : (0:ℝ) < 2^k)]
  linarith [mul_le_mul_of_nonneg_left hm' (le_of_not_ge hneg)]

/-- Appendix E, Theorem 11(iii), counting with a vanishing preparation fraction. -/
theorem density_full (m : ℕ → ℕ) (hm : ∀ k, 1 ≤ m k ∧ m k ≤ 2^k)
    (ht : Tendsto (fun k => (m k : ℝ) / (2:ℝ)^k) atTop (𝓝 0)) (N : ℕ) :
    lowerDensity (goodEpochs m ∩ Set.Ici N) = 1 := by
  let S := goodEpochs m ∩ Set.Ici N
  refine le_antisymm ?_ ?_
  · apply liminf_le_of_le (ratio_nonneg S)
    intro b hb
    obtain ⟨n, hn, hn'⟩ := (hb.and (ratio_le_one S)).exists
    exact hn.trans hn'
  · have hlim : Tendsto (fun ε : ℝ => (1-ε)/(1+ε)) (𝓝[>] 0) (𝓝 1) := by
      have ht' : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa [Pi.div_def] using ((tendsto_const_nhds (x := (1:ℝ))).sub ht').div
        ((tendsto_const_nhds (x := (1:ℝ))).add ht') (by norm_num)
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with ε he he'
    change 0 < ε at he
    obtain ⟨K, hK⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds he))
    apply density_lower he he' S (max N (2^K))
    rintro i hi ⟨k, hl, hu⟩
    have hk : K ≤ k := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ K from h)
      omega
    have hm' : m k ≤ fixedLength ε k := by
      have hp : (0:ℝ) < 2^k := by
        exact_mod_cast (show 0 < m k from (hm k).1).trans_le (hm k).2
      have hmε := (div_lt_iff₀ hp).mp (hK k hk)
      exact Nat.cast_le (α := ℝ) |>.mp (hmε.le.trans (Nat.le_ceil _))
    exact ⟨⟨k, by omega, hu⟩, le_trans (le_max_left _ _) hi⟩

end AccelerationGradientNorm
end
