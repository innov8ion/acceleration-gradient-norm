module

public import AccelerationGradientNorm.Lemmas.Rigidity

public section
noncomputable section
open Filter
open scoped ENNReal Topology
namespace AccelerationGradientNorm

/-- For L > 0, if the average record slope is eventually bounded by every
t > a ≥ 0, the plateau estimate gives the reciprocal lower bound. Taking the
reciprocal in the extended nonnegative reals includes the case a = 0. -/
private theorem plateau_slope (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ t : ℝ, a < t → ∀ᶠ n : ℕ in atTop, record β n / n ≤ t) :
    (ENNReal.ofReal a)⁻¹ ≤ liminf (scaled β L b) atTop := by
  have ht : Tendsto (fun t : ℝ => (ENNReal.ofReal t)⁻¹) (𝓝[>] a)
      (𝓝 (ENNReal.ofReal a)⁻¹) :=
    tendsto_inv_iff.2 (ENNReal.continuous_ofReal.continuousWithinAt.tendsto)
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t hat
  change a < t at hat
  have ht0 := ha.trans_lt hat
  obtain ⟨s, has, hst⟩ := exists_between hat
  rw [← ENNReal.ofReal_inv_of_pos ht0, ← one_div]
  apply le_liminf_of_le (by isBoundedDefault)
  have hc := tendsto_const_div_atTop_nhds_zero_nat (1/2 : ℝ)
  filter_upwards [h s has, hc.eventually_lt_const (sub_pos.mpr hst),
    eventually_gt_atTop 0] with n hn he hn'
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (scale_lower (plateau_bound β L hL b n hn'))
  have hd : 0 < record β n + 1/2 := by linarith [row_nonneg β n]
  have hu : (record β n + 1/2) / n ≤ t := by rw [add_div]; linarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)] at hu
  rw [← mul_div_assoc, div_le_div_iff₀ ht0 hd]
  linarith

/-- For L > 0, assume the average record slope and the record increments
both converge to a > 0. Every sufficiently late step sets a new record.
Replacing the factor n+1 by n gives a lower bound with a direct limit. -/
private theorem crossing_slope (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (a : ℝ) (ha : 0 < a)
    (hB : Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 a))
    (hΔ : Tendsto (fun n => record β (n+1) - record β n) atTop (𝓝 a)) :
    ENNReal.ofReal ((a-1)^2/a) ≤ liminf (scaled β L b) atTop := by
  have hu : Tendsto (fun n : ℕ => (record β n + 1/2) / n) atTop (𝓝 a) := by
    simpa only [add_div, add_zero] using
      hB.add (tendsto_const_div_atTop_nhds_zero_nat (1/2 : ℝ))
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (((hΔ.sub_const 1).pow 2).div hu ha.ne')
  rw [← liminf_nat_add (scaled β L b) 1]
  refine ht.liminf_eq.symm.trans_le (liminf_le_liminf ?_)
  filter_upwards [hΔ.eventually_const_lt ha] with n hn
  have hj := sub_pos.mp hn
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (scale_lower (crossing_bound β L hL b n hj))
  have hd : 0 < record β n + 1/2 := by linarith [row_nonneg β n]
  dsimp
  rw [div_div_eq_mul_div, mul_comm _ (n : ℝ), mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)

theorem slope_bound_proof (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (a : ℝ) (ha : 0 < a)
    (hB : Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 a))
    (hΔ : Tendsto (fun n => record β (n+1) - record β n) atTop (𝓝 a)) :
    let M := max (1/a) ((a-1)^2/a)
    1/2 ≤ M ∧ (M = 1/2 ↔ a = 2) ∧ ENNReal.ofReal M ≤ liminf (scaled β L b) atTop := by
  intro M
  have hstrict : a ≠ 2 → 1/2 < M := by
    intro hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_of_lt_of_le ((lt_div_iff₀ ha).mpr (by linarith)) (le_max_left _ _)
    · exact lt_of_lt_of_le ((lt_div_iff₀ ha).mpr (by nlinarith)) (le_max_right _ _)
  constructor
  · by_cases he : a = 2
    · norm_num [M, he]
    · exact (hstrict he).le
  constructor
  · constructor
    · exact fun h => by_contra fun hne => (hstrict hne).ne h.symm
    · intro he
      norm_num [M, he]
  · have hp := plateau_slope β L hL b a ha.le
      (fun _ ht => (hB.eventually_lt_const ht).mono fun _ hn => hn.le)
    rw [← ENNReal.ofReal_inv_of_pos ha, ← one_div] at hp
    unfold M
    rw [ENNReal.ofReal_max]
    exact max_le hp (crossing_slope β L hL b a ha hB hΔ)

theorem zero_slope_proof (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (hB : Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 0)) :
    Tendsto (scaled β L b) atTop (𝓝 ⊤) := by
  have hp := plateau_slope β L hL b 0 le_rfl
    (fun _ ht => (hB.eventually_lt_const ht).mono fun _ hn => hn.le)
  rw [ENNReal.ofReal_zero, ENNReal.inv_zero] at hp
  exact tendsto_of_le_liminf_of_limsup_le hp le_top

theorem small_record_proof (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (h : ∀ a : ℝ, 2 < a → ∀ᶠ n : ℕ in atTop, record β n / n ≤ a) :
    ENNReal.ofReal (1/2) ≤ liminf (scaled β L b) atTop := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact plateau_slope β L hL b 2 (by norm_num) h

end AccelerationGradientNorm
end
