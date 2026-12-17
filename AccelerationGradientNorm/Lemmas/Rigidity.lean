module

public import AccelerationGradientNorm.Lemmas.Limits

public section
noncomputable section
open Filter
open scoped ENNReal Topology
namespace AccelerationGradientNorm

/-- Proposition 3. At slopes at most two we use the plateau, including
the zero-slope case. At larger slopes we use threshold crossing. -/
theorem regular_growth_bound (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (a : ℝ) (ha : 0 ≤ a)
    (hB : Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 a))
    (hΔ : Tendsto (fun n => record β (n+1) - record β n) atTop (𝓝 a)) :
    ENNReal.ofReal (1/2) ≤ liminf (scaled β L b) atTop := by
  have hu : Tendsto (fun n : ℕ => (record β n + 1/2) / n) atTop (𝓝 a) := by
    simpa only [add_div, add_zero] using
      hB.add (tendsto_const_div_atTop_nhds_zero_nat (1/2 : ℝ))
  rcases le_or_gt a 2 with ha2 | ha2
  · have ht : Tendsto (fun t : ℝ => ENNReal.ofReal (1/t)) (𝓝[>] 2)
        (𝓝 (ENNReal.ofReal (1/2))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.div nhdsWithin_le_nhds (by norm_num))
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 2 < t at ht
    apply le_liminf_of_le (by isBoundedDefault)
    filter_upwards [hu.eventually_lt_const (ha2.trans_lt ht), eventually_gt_atTop 0] with n hn hn'
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (scale_lower (plateau_bound β L hL b n hn'))
    have hd : 0 < record β n + 1/2 := by linarith [row_nonneg β n]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n)] at hn
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith : 0 < t) hd]
    linarith
  · have hinc := hΔ.eventually_const_lt (show 1 + a/2 < a by linarith)
    have hrow := hu.eventually_lt_const (show a < a^2 / 2 by nlinarith)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hinc
    apply le_liminf_of_le (by isBoundedDefault)
    filter_upwards [hrow, eventually_gt_atTop N] with n hn hn'
    cases n with
    | zero => omega
    | succ n =>
      have hj := hN n (by omega)
      have hlt : record β n < record β (n+1) := by linarith
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (scale_lower (crossing_bound β L hL b n hlt))
      have hd : 0 < record β n + 1/2 := by linarith [row_nonneg β n]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n.succ)] at hn
      rw [← mul_div_assoc, le_div_iff₀ hd]
      have hs : (a/2)^2 ≤ (record β (n+1) - record β n - 1)^2 :=
        pow_le_pow_left₀ (div_nonneg ha (by norm_num)) (by linarith) _
      linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (n+1))]

private lemma root_half : root (1/2) = 2 := by
  unfold root
  rw [show (1/2 : ℝ)^2 + 4*(1/2) = (3/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Appendix C, dependence of the fixed point on the nonnegative limsup. -/
theorem root_comparison :
    Continuous root ∧ StrictMonoOn root (Set.Ici 0) ∧
    (∀ γ : ℝ, 0 < γ → γ < 1/2 → root γ < 1/γ) ∧
    (∀ γ : ℝ, 1/2 < γ → 1 / root γ < 1/2) := by
  have hm : StrictMonoOn root (Set.Ici 0) := by
    intro x hx y _ hxy
    change 0 ≤ x at hx
    have ht : Real.sqrt (x^2 + 4*x) ≤ Real.sqrt (y^2 + 4*y) :=
      Real.sqrt_le_sqrt (by nlinarith)
    unfold root
    linarith
  refine ⟨by unfold root; fun_prop,hm,?_,?_⟩
  · intro γ hγ h
    have h1 := hm (Set.mem_Ici.mpr hγ.le) (Set.mem_Ici.mpr (by norm_num)) h
    rw [root_half] at h1
    exact h1.trans ((lt_div_iff₀ hγ).mpr (by linarith))
  · intro γ h
    have h1 := hm (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith)) h
    rw [root_half] at h1
    exact one_div_lt_one_div_of_lt (by norm_num) h1

/-- Theorem 4 deduced directly from Corollary 5. -/
theorem lower_from_tradeoff (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool) :
    ENNReal.ofReal (1/2) ≤ limsup (scaled β L b) atTop := by
  rcases tradeoff_bound β L hL b with h | ⟨γ,hγ,he,_,hl⟩
  · rw [h]; exact le_top
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  by_contra! h
  have ht := root_comparison.2.1 (Set.mem_Ici.mpr hγ) (Set.mem_Ici.mpr (by norm_num)) h
  rw [root_half] at ht
  have hu := (le_trans hl liminf_le_limsup).trans he.le
  exact ((one_div_lt_one_div_of_lt (root_pos hγ) ht).trans_le
    ((ENNReal.ofReal_le_ofReal_iff hγ).mp hu)).not_ge h.le

/-- The equality case of Corollary 5. -/
theorem optimal_convergence_bound (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (h : limsup (scaled β L b) atTop = ENNReal.ofReal (1/2)) :
    Tendsto (scaled β L b) atTop (𝓝 (ENNReal.ofReal (1/2))) := by
  refine tendsto_of_liminf_eq_limsup (le_antisymm (le_trans liminf_le_limsup h.le) ?_) h
  rcases tradeoff_bound β L hL b with htop | ⟨γ, hγ, he, _, hl⟩
  · exact (ENNReal.ofReal_ne_top (h.symm.trans htop)).elim
  · have hg := (ENNReal.ofReal_eq_ofReal_iff hγ (by norm_num)).mp (he.symm.trans h)
    rwa [hg, root_half] at hl

/-- Appendix D.2. Squeeze the shifted average using the plateau and scalar
growth estimates for caps arbitrarily close to one half. -/
private lemma shifted_record_limit (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (h : limsup (scaled β L b) atTop = ENNReal.ofReal (1/2)) :
    Tendsto (fun n : ℕ => (record β n + 1/2) / n) atTop (𝓝 2) := by
  have hr : ∀ᶠ γ : ℝ in 𝓝[>] (1/2), 1/2 < γ := self_mem_nhdsWithin
  apply tendsto_order.2
  constructor
  · intro a ha
    have hm : Tendsto (fun γ : ℝ => γ * a) (𝓝[>] (1/2)) (𝓝 (1/2 * a)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const a
    obtain ⟨γ, hγ, hga⟩ := (hr.and (hm.eventually_lt_const (show 1/2 * a < 1 by linarith))).exists
    have hp : 0 < γ := by linarith
    have hc : limsup (scaled β L b) atTop < ENNReal.ofReal γ := by
      rw [h]
      exact (ENNReal.ofReal_lt_ofReal_iff hp).mpr hγ
    filter_upwards [eventually_lt_of_limsup_lt hc, eventually_gt_atTop 0] with n hn hn'
    have hu := (ENNReal.ofReal_lt_ofReal_iff hp).mp
      ((scale_lower (plateau_bound β L hL b n hn')).trans_lt hn)
    have hd : 0 < record β n + 1/2 := by linarith [row_nonneg β n]
    have hn0 : 0 < (n : ℝ) := by positivity
    rw [← mul_div_assoc, div_lt_iff₀ hd] at hu
    rw [lt_div_iff₀ hn0]
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith [mul_lt_mul_of_pos_right hga hn0]
  · intro a ha
    have hc : Continuous root := by unfold root; fun_prop
    have ht : Tendsto root (𝓝[>] (1/2)) (𝓝 2) := by
      simpa only [root_half] using
        (hc.continuousWithinAt (x := (1/2 : ℝ)) (s := Set.Ioi (1/2))).tendsto
    obtain ⟨γ, hγ, hga⟩ := (hr.and (ht.eventually_lt_const ha)).exists
    have hp : 0 < γ := by linarith
    have hcap : limsup (scaled β L b) atTop < ENNReal.ofReal γ := by
      rw [h]
      exact (ENNReal.ofReal_lt_ofReal_iff hp).mpr hγ
    obtain ⟨c, hgc, hca⟩ := exists_between hga
    have hg := scalar_growth_bound (record β) (row_nonneg β) (rows_mono β)
      γ hp (increment_cap β L hL b γ hp hcap) c hgc
    filter_upwards [hg] with n hn
    exact hn.trans_lt hca

/-- Appendix D.2, positive part of the increment error under the optimal limsup
and shifted average hypotheses for L > 0. -/
private lemma increment_excess_limit (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (h : limsup (scaled β L b) atTop = ENNReal.ofReal (1/2))
    (hu : Tendsto (fun n : ℕ => (record β n + 1/2) / n) atTop (𝓝 2)) :
    Tendsto (fun n => max (record β (n+1) - record β n - 2) 0) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le (le_max_right _ _)
  · intro ε hε
    let γ := 1/2 + ε
    have hp : 0 < γ := by unfold γ; positivity
    have hc : limsup (scaled β L b) atTop < ENNReal.ofReal γ := by
      rw [h, ENNReal.ofReal_lt_ofReal_iff hp]
      exact lt_add_of_pos_right _ hε
    have he : γ * 2 < (1 + ε)^2 := by unfold γ; nlinarith
    filter_upwards [increment_cap β L hL b γ hp hc,
      (hu.const_mul γ).eventually_lt_const he, eventually_gt_atTop 0] with n hn harg hn'
    have hs : Real.sqrt (γ * (record β n + 1/2) / (n+1 : ℝ)) < 1 + ε := by
      rw [Real.sqrt_lt' (by positivity)]
      rw [← mul_div_assoc] at harg
      refine lt_of_le_of_lt (div_le_div_of_nonneg_left ?_ (by positivity) (by linarith)) harg
      exact mul_nonneg hp.le (by linarith [row_nonneg β n])
    exact max_lt (by linarith) hε

/-- Record-growth rigidity from Appendix D.2. -/
theorem rigidity_bound (β : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 < L) (b : Bool)
    (h : limsup (scaled β L b) atTop = ENNReal.ofReal (1/2)) :
    Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 2) ∧
    Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range n, |record β (k+1) - record β k - 2|) / n) atTop (𝓝 0) := by
  have hu := shifted_record_limit β L hL b h
  have hB : Tendsto (fun n : ℕ => record β n / n) atTop (𝓝 2) := by
    simpa only [← sub_div, add_sub_cancel_right, sub_zero] using
      hu.sub (tendsto_const_div_atTop_nhds_zero_nat (1/2 : ℝ))
  refine ⟨hB, ?_⟩
  have hex := increment_excess_limit β L hL b h hu
  have ht := ((hex.cesaro.const_mul 2).add_const 2).sub hB
  rw [mul_zero, zero_add, sub_self] at ht
  have habs (x : ℝ) : |x - 2| = 2 * max (x - 2) 0 + 2 - x := by
    rcases le_total 0 (x - 2) with hx | hx
    · rw [abs_of_nonneg hx, max_eq_left hx]
      ring
    · rw [abs_of_nonpos hx, max_eq_right hx]
      ring
  have hzero : record β 0 = 0 := by simp [record]
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [habs]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_range_sub, hzero, sub_zero]
  field_simp

end AccelerationGradientNorm
end
