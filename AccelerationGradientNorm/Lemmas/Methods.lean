module

public import AccelerationGradientNorm.Lemmas.Rigidity

public section
noncomputable section
open Filter
open scoped ENNReal Topology
namespace AccelerationGradientNorm

private lemma record_eq_of_max (β : ℕ → ℕ → ℝ) (n : ℕ)
    (h : ∀ k ≤ n, (∑ i ∈ Finset.range k, β i k) ≤ ∑ i ∈ Finset.range n, β i n) :
    record β n = ∑ i ∈ Finset.range n, β i n := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun k hk => h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  · exact Finset.le_sup' (fun k => ∑ i ∈ Finset.range k, β i k)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))

theorem gd_records_proof (h : ℕ → ℝ) (hp : ∀ i, 0 < h i) :
    let β := fun i (_ : ℕ) => h i
    (∀ n, record β n = ∑ i ∈ Finset.range n, h i) ∧
    (∀ n, record β (n+1) - record β n = h n) ∧
    ∀ a : ℝ, Tendsto h atTop (𝓝 a) → Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 a) := by
  intro β
  have hmono : Monotone (fun n => ∑ i ∈ Finset.range n, h i) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (hp n).le
  have he (n : ℕ) : record β n = ∑ i ∈ Finset.range n, h i :=
    record_eq_of_max β n fun _ hk => hmono hk
  refine ⟨he, ?_, ?_⟩
  · intro n
    rw [he, he, Finset.sum_range_succ, add_sub_cancel_left]
  · intro a ha
    simpa only [he, div_eq_inv_mul] using ha.cesaro

/-- The two Huber lower bounds for gradient descent with positive steps and L > 0.
At horizon n+1 the crossing bound uses the sum before the last step. -/
theorem gd_huber (h : ℕ → ℝ) (hp : ∀ i, 0 < h i) (L : ℝ) (hL : 0 < L) (b : Bool) :
    (∀ N : ℕ, 0 < N → ENNReal.ofReal (1 / ((∑ i ∈ Finset.range N, h i) + 1/2)) ≤
      performance (fun i _ => h i) L b N) ∧
    ∀ n : ℕ, ENNReal.ofReal ((h n - 1)^2 / ((∑ i ∈ Finset.range n, h i) + 1/2)) ≤
      performance (fun i _ => h i) L b (n+1) := by
  obtain ⟨he, hd, _⟩ := gd_records_proof h hp
  constructor
  · intro N hN
    simpa only [he] using plateau_bound (fun i _ => h i) L hL b N hN
  · intro n
    have hx := crossing_bound (fun i _ => h i) L hL b n
      (sub_pos.mp ((hp n).trans_eq (hd n).symm))
    rw [hd, he] at hx
    exact hx

theorem gd_concentration_proof (h : ℕ → ℝ) (hp : ∀ i, 0 < h i) (L : ℝ) (hL : 0 < L)
    (b : Bool) (ho : limsup (scaled (fun i _ => h i) L b) atTop = ENNReal.ofReal (1/2))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (((Finset.range n).filter fun i => ε ≤ |h i - 2|).card : ℝ) / n)
      atTop (𝓝 0) := by
  have hmean := (rigidity_bound (fun i _ => h i) L hL b ho).2
  simp only [(gd_records_proof h hp).2.1] at hmean
  have ht := hmean.div_const ε
  rw [zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => by positivity) ?_
  intro n
  dsimp
  rw [div_right_comm _ (n : ℝ) ε]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  rw [le_div_iff₀ hε]
  let s := (Finset.range n).filter fun i => ε ≤ |h i - 2|
  calc
    (s.card : ℝ) * ε = ∑ _i ∈ s, ε := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, |h i - 2| := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i ∈ Finset.range n, |h i - 2| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _

/-- Sum a row padded by zeros up to the horizon of the recurrence. -/
private lemma sum_padded (f : ℕ → ℝ) (c : ℝ) {n m : ℕ} (hn : n ≤ m) :
    (∑ i ∈ Finset.range m, if i < n then c * f i else 0) = c * ∑ i ∈ Finset.range n, f i := by
  have he : (Finset.range m).filter (fun i => i < n) = Finset.range n := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, he, Finset.mul_sum]

/-- On a tail satisfying the affine recurrence with |μ| < 1, the increment error decays geometrically. -/
private lemma heavy_ball_increment (d : ℕ → ℝ) (α μ : ℝ) (hm : |μ| < 1)
    (hd : ∀ᶠ n in atTop, d (n+1) = μ * d n + α) :
    Tendsto d atTop (𝓝 (α/(1-μ))) := by
  let a := α/(1-μ)
  have hden : 0 < 1 - μ := sub_pos.mpr (abs_lt.mp hm).2
  have hfix : a * (1-μ) = α := div_mul_cancel₀ _ hden.ne'
  obtain ⟨N, hN⟩ := eventually_atTop.1 hd
  have hpow (n : ℕ) : d (n+N) - a = μ^n * (d N - a) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_add, hN _ (by omega), pow_succ', mul_assoc, ← ih]
      linarith
  apply (tendsto_add_atTop_iff_nat N).mp
  have ht := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hm).mul_const (d N - a)).add_const a
  rw [zero_mul, zero_add] at ht
  exact ht.congr fun n => (sub_eq_iff_eq_add.mp (hpow n)).symm

/-- Row sums tending to infinity overtake the maximum of any finite prefix.
With eventual monotonicity, the record then agrees with the current row sum. -/
private lemma eventual_record (β : ℕ → ℕ → ℝ) (s : ℕ → ℝ)
    (hs : ∀ n, s n = ∑ i ∈ Finset.range n, β i n)
    (hdiv : Tendsto s atTop atTop) (hinc : ∀ᶠ n in atTop, s n ≤ s (n+1)) :
    ∀ᶠ n in atTop, record β n = s n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hinc
  have hmono := monotoneOn_nat_Ici_of_le_succ hN
  filter_upwards [hdiv.eventually (eventually_ge_atTop (record β N))] with n hn
  rw [hs n]
  apply record_eq_of_max
  intro k hk
  rw [← hs n]
  rcases le_total k N with h | h
  · exact le_trans (Finset.le_sup' (fun j => ∑ i ∈ Finset.range j, β i j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h))) hn
  · rw [← hs k]
    exact hmono h (h.trans hk) hk

theorem heavy_ball_records_proof (β : ℕ → ℕ → ℝ) (α μ : ℝ) (ha : 0 < α) (hm : |μ| < 1)
    (hr : ∀ᶠ n in atTop, ∀ i < n+2, β i (n+2) =
      (if i < n+1 then (1+μ)*β i (n+1) else 0) -
      (if i < n then μ*β i n else 0) + (if i = n+1 then α else 0)) :
    (∀ᶠ n in atTop, record β n = ∑ i ∈ Finset.range n, β i n) ∧
    Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 (α/(1-μ))) ∧
    Tendsto (fun n => record β (n+1) - record β n) atTop (𝓝 (α/(1-μ))) := by
  let s := fun n => ∑ i ∈ Finset.range n, β i n
  let d := fun n => s (n+1) - s n
  have hd : Tendsto d atTop (𝓝 (α/(1-μ))) := by
    apply heavy_ball_increment d α μ hm
    filter_upwards [hr] with n hn
    have he : s (n+2) = (1+μ)*s (n+1) - μ*s n + α := by
      unfold s
      rw [Finset.sum_congr rfl (fun i hi => hn i (Finset.mem_range.mp hi)),
        Finset.sum_add_distrib, Finset.sum_sub_distrib,
        sum_padded (fun i => β i (n+1)) (1+μ) (Nat.le_succ (n+1)),
        sum_padded (fun i => β i n) μ (show n ≤ n+2 by omega),
        Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self (n+1)))]
    unfold d
    rw [he]
    ring
  have hmean : Tendsto (fun n : ℕ => s n / n) atTop (𝓝 (α/(1-μ))) := by
    have hz : s 0 = 0 := by simp [s]
    simpa only [d, Finset.sum_range_sub, hz, sub_zero, div_eq_inv_mul] using hd.cesaro
  have hpos : 0 < α/(1-μ) := div_pos ha (sub_pos.mpr (abs_lt.mp hm).2)
  have hdiv : Tendsto s atTop atTop := by
    apply (hmean.pos_mul_atTop hpos (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  have he := eventual_record β s (fun _ => rfl) hdiv
    ((hd.eventually (lt_mem_nhds hpos)).mono fun _ h => (sub_pos.mp h).le)
  refine ⟨he, hmean.congr' ?_, hd.congr' ?_⟩
  · filter_upwards [he] with n hn
    rw [hn]
  · filter_upwards [he, (tendsto_add_atTop_nat 1).eventually he] with n hn hn'
    exact congrArg₂ (· - ·) hn'.symm hn.symm

end AccelerationGradientNorm
end
