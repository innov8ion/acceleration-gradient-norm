module

public import AccelerationGradientNorm.Basic
public import AccelerationGradientNorm.Lemmas.Huber
public import AccelerationGradientNorm.Lemmas.Growth

public section
noncomputable section
open Filter Topology
open scoped ENNReal
namespace AccelerationGradientNorm

private theorem row_nonneg (β : ℕ → ℕ → ℝ) (n : ℕ) : 0 ≤ record β n := by
  have h := Finset.le_sup' (fun k => ∑ i ∈ Finset.range k, β i k)
    (show 0 ∈ Finset.range (n+1) by simp)
  simp only [Finset.range_zero, Finset.sum_empty] at h
  exact h

private theorem rows_mono (β : ℕ → ℕ → ℝ) : Monotone (record β) := by
  intro m n h
  exact Finset.sup'_mono _ (Finset.range_mono (Nat.succ_le_succ h)) _

private theorem root_pos {γ : ℝ} (h : 0 ≤ γ) : 0 < root γ := by
  unfold root
  positivity

/-- Scale a real lower bound before using a cap on the extended-real performance. -/
private theorem scale_lower {β : ℕ → ℕ → ℝ} {L : ℝ} {b : Bool} {n : ℕ} {r : ℝ}
    (h : ENNReal.ofReal r ≤ performance β L b n) :
    ENNReal.ofReal (n * r) ≤ scaled β L b n := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  exact mul_le_mul_right h _

/-- For L > 0 and γ > 0 strictly above the limsup of scaled performance,
the threshold-crossing inequality eventually bounds each record increment. -/
private theorem increment_cap (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (γ : ℝ) (hγ : 0 < γ) (hc : limsup (scaled β L b) atTop < ENNReal.ofReal γ) :
    ∀ᶠ n in atTop, record β (n+1) - record β n ≤
      1 + Real.sqrt (γ * (record β n + 1/2) / (n+1 : ℝ)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hc)
  filter_upwards [eventually_ge_atTop N] with n hn
  by_cases hj : record β n < record β (n+1)
  · have ht := (scale_lower (crossing_bound β L hL b n hj)).trans (hN (n+1) (by omega)).le
    have hu := (ENNReal.ofReal_le_ofReal_iff hγ.le).mp ht
    push_cast at hu
    have hd : 0 < record β n + 1/2 := by linarith [row_nonneg β n]
    have hn' : 0 < (n : ℝ) + 1 := by positivity
    rw [← mul_div_assoc, div_le_iff₀ hd] at hu
    rw [add_comm (1 : ℝ), ← sub_le_iff_le_add]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hn', mul_comm]
    exact hu
  · linarith [Real.sqrt_nonneg (γ * (record β n + 1/2) / (n+1 : ℝ))]

/-- For L > 0 and γ > 0 strictly above the limsup of scaled performance,
the plateau inequality gives a liminf of at least 1 / root γ after taking
the limit in the bound on the average record slope. -/
private theorem lower_of_cap (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (γ : ℝ) (hγ : 0 < γ) (hc : limsup (scaled β L b) atTop < ENNReal.ofReal γ) :
    ENNReal.ofReal (1 / root γ) ≤ liminf (scaled β L b) atTop := by
  have hg := scalar_growth_bound (record β) (row_nonneg β) (rows_mono β)
    γ hγ (increment_cap β L hL b γ hγ hc)
  have hr := root_pos hγ.le
  have ht : Tendsto (fun a : ℝ => ENNReal.ofReal (1/a)) (𝓝[>] (root γ))
      (𝓝 (ENNReal.ofReal (1 / root γ))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.div nhdsWithin_le_nhds hr.ne')
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with a ha
  change root γ < a at ha
  have ha' := hr.trans ha
  apply le_liminf_of_le (by isBoundedDefault)
  filter_upwards [hg a ha, eventually_gt_atTop 0] with n hn hn'
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (scale_lower (plateau_bound β L hL b n hn'))
  have hd : 0 < record β n + 1/2 := by linarith [row_nonneg β n]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)] at hn
  rw [← mul_div_assoc, div_le_div_iff₀ ha' hd]
  linarith

/-- Theorem 4. Anytime lower bound for L > 0, including the real line alone. -/
theorem anytime_bound (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool) :
    ENNReal.ofReal (1/2) ≤ limsup (scaled β L b) atTop := by
  by_contra! h
  have hl := lower_of_cap β L hL b (1/2) (by norm_num) h
  have hr : root (1/2) = 2 := by
    have hs : Real.sqrt ((1/2)^2 + 4*(1/2)) = 3/2 := by
      rw [show (1/2 : ℝ)^2 + 4*(1/2) = (3/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    unfold root
    rw [hs]
    norm_num
  rw [hr] at hl
  exact h.not_ge (hl.trans (liminf_le_limsup))

/-- Corollary 5. For L > 0, either the limsup of scaled performance is infinite
or the liminf has the stated strictly positive lower bound. Only the finite
branch uses the real value γ. -/
theorem tradeoff_bound (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool) :
    limsup (scaled β L b) atTop = ⊤ ∨
    (∃ γ : ℝ, 0 ≤ γ ∧ limsup (scaled β L b) atTop = ENNReal.ofReal γ ∧
      0 < 1 / root γ ∧ ENNReal.ofReal (1 / root γ) ≤ liminf (scaled β L b) atTop) := by
  by_cases h : limsup (scaled β L b) atTop = ⊤
  · exact Or.inl h
  let γ := (limsup (scaled β L b) atTop).toReal
  have hγ : 0 ≤ γ := ENNReal.toReal_nonneg
  have he : limsup (scaled β L b) atTop = ENNReal.ofReal γ :=
    (ENNReal.ofReal_toReal h).symm
  refine Or.inr ⟨γ, hγ, he, one_div_pos.mpr (root_pos hγ), ?_⟩
  have hr : Continuous root := by unfold root; fun_prop
  have ht : Tendsto (fun t : ℝ => ENNReal.ofReal (1 / root t)) (𝓝[>] γ)
      (𝓝 (ENNReal.ofReal (1 / root γ))) := by
    apply ContinuousWithinAt.tendsto
    apply ContinuousAt.continuousWithinAt
    exact ENNReal.continuous_ofReal.continuousAt.comp
      (continuousAt_const.div hr.continuousAt (root_pos hγ).ne')
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht'
  change γ < t at ht'
  have hp := hγ.trans_lt ht'
  apply lower_of_cap β L hL b t hp
  rw [he]
  exact (ENNReal.ofReal_lt_ofReal_iff hp).mpr ht'

end AccelerationGradientNorm
end
