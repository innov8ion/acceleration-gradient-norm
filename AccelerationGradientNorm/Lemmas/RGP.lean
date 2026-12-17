module

public import AccelerationGradientNorm.Lemmas.Smooth

public section
noncomputable section
open Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace AccelerationGradientNorm

/-- The RGP multiplier identity and the strict bounds on each positive-index step. -/
theorem step_data (k : ℕ) :
    1 < rgpStep (k+1) ∧ rgpStep (k+1) < 2 ∧
    (2 - rgpStep k) * (rgpStep (k+1) - 1)^2 = 2 - rgpStep (k+1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hk : rgpStep k < 2 := by
      cases k with
      | zero => change (0:ℝ) < 2; norm_num
      | succ n => exact (ih n (by omega)).2.1
    let s := Real.sqrt (9 - 4 * rgpStep k)
    have hs : s^2 = 9 - 4 * rgpStep k := Real.sq_sqrt (by linarith)
    have h1 : 1 < s := by nlinarith [show 0 ≤ s from Real.sqrt_nonneg _]
    have hd : 0 < 1 + s := by linarith
    rw [show rgpStep (k+1) = 1 + 2/(1+s) from rfl]
    refine ⟨lt_add_of_pos_right _ (by positivity), ?_, ?_⟩
    · have h : 2/(1+s) < 1 := (div_lt_one hd).mpr (by linarith)
      linarith
    · field_simp
      linarith

private def stepSum (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, rgpStep (i+1)

private theorem step_telescope (n : ℕ) : 1 / (2 - rgpStep n) = 1/2 + stepSum n := by
  induction n with
  | zero => norm_num [rgpStep,stepSum]
  | succ k ih =>
    obtain ⟨_,hh,he⟩ := step_data k
    have h0 : rgpStep k < 2 := by
      cases k with
      | zero => norm_num [rgpStep]
      | succ j => exact (step_data j).2.1
    rw [show stepSum (k+1) = stepSum k + rgpStep (k+1) from Finset.sum_range_succ _ _,
      ← add_assoc, ← ih]
    have hu := sub_pos.mpr h0
    have hv := sub_pos.mpr hh
    field_simp
    linarith

theorem rgp_steps_bound :
    (∀ k : ℕ, 1 < rgpStep (k+1) ∧ rgpStep (k+1) < 2) ∧
    (∀ N : ℕ, 1 / (2 - rgpStep N) = 1/2 + ∑ i ∈ Finset.range N, rgpStep (i+1)) ∧
    Tendsto rgpStep atTop (𝓝 2) := by
  refine ⟨fun k => ⟨(step_data k).1,(step_data k).2.1⟩, step_telescope, ?_⟩
  have ht : Tendsto (fun n => 1 / (2 - rgpStep n)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    rw [step_telescope]
    have h : (n:ℝ) ≤ stepSum n := by
      simpa [stepSum] using Finset.sum_le_sum
        (s := Finset.range n) (fun i _ => (step_data i).1.le)
    linarith
  have h := (tendsto_const_nhds (x := (2:ℝ))).sub ht.inv_tendsto_atTop
  simpa [one_div] using h

-- G and H are successive squared gradient norms, C the inner product,
-- D the function decrease multiplied by L, S the cumulative previous step.
private theorem rgp_step (S h D G H C : ℝ) (h₁ : 1 < h) (h₂ : h < 2)
    (sched : (2-h) * (S+h+1/2) = 1)
    (forward : (G+H)/2 + (h-1)*C ≤ D)
    (backward : (G+H)/2 - C - h*G ≤ -D) :
    (S+h)*H ≤ S*G + D := by
  have hf := sub_nonneg.mpr forward
  have hb := sub_nonneg.mpr backward
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h₂)
  have comb := add_nonneg hf (mul_nonneg (sub_nonneg.mpr h₁.le) hb)
  have he : ((2-h) * (S+h+1/2)) * (G-H) = 1 * (G-H) := by rw [sched]
  linarith only [comb, he]

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {g : E → E} {L : ℝ}

private theorem rgp_potential (hL : 0 < L) (hc : ConvexOn ℝ Set.univ f)
    (hd : ∀ y, HasGradientAt f (g y) y)
    (hl : ∀ x y, ‖g x - g y‖ ≤ L * ‖x-y‖)
    (x y : E) (S h : ℝ) (h₁ : 1 < h) (h₂ : h < 2)
    (sched : (2-h) * (S+h+1/2) = 1) (hy : y = x - (h/L) • g x) :
    (S+h)*‖g y‖^2 ≤ S*‖g x‖^2 + L*(f x-f y) := by
  have a := smooth_interpolation hL hc hd hl x y
  have b := smooth_interpolation hL hc hd hl y x
  have hxy : x-y = (h/L) • g x := by rw [hy, sub_sub_cancel]
  rw [hxy, real_inner_smul_right, real_inner_comm (g x) (g y), norm_sub_sq_real] at a
  rw [← neg_sub x y, hxy, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_sub_rev, norm_sub_sq_real] at b
  have he : L*(h/L) = h := by field_simp
  apply rgp_step S h _ _ _ ⟪g x,g y⟫ h₁ h₂ sched
  · linarith only [a, congrArg (fun z : ℝ => z * ⟪g x,g y⟫) he]
  · linarith only [b, congrArg (fun z : ℝ => z * ‖g x‖^2) he]

private theorem rgp_upper (hL : 0 < L) {N : ℕ} {r : ℝ≥0∞}
    (hr : realizes E rgpTable L N r) : r ≤ ENNReal.ofReal (2-rgpStep N) := by
  obtain ⟨f,g,z,x,hc,hd,hl,hz,hpos,hx,rfl⟩ := hr
  have hpot (n : ℕ) (hn : n ≤ N) :
      stepSum n * ‖g (x n)‖^2 ≤ L * (f (x 0)-f (x n)) := by
    induction n with
    | zero => simp [stepSum]
    | succ k ih =>
      obtain ⟨h1,h2,_⟩ := step_data k
      have hh : stepSum (k+1) = stepSum k + rgpStep (k+1) := Finset.sum_range_succ _ _
      have he := step_telescope (k+1)
      rw [hh, add_comm (1/2:ℝ), div_eq_iff (sub_pos.mpr h2).ne', mul_comm, eq_comm] at he
      have hy : x (k+1) = x k - (rgpStep (k+1)/L) • g (x k) := by
        rw [hx (k+1) hn, Finset.sum_range_succ, smul_add, smul_smul,
          ← sub_sub, show (1/L) * rgpTable k (k+1) = rgpStep (k+1)/L from by
            unfold rgpTable; ring]
        exact congrArg (fun u => u - (rgpStep (k+1)/L) • g (x k)) (hx k (by omega)).symm
      rw [hh]
      linarith only [ih (by omega), rgp_potential hL hc hd hl _ _ _ _ h1 h2 he hy]
  have hn : 0 < 2-rgpStep N := by
    cases N with
    | zero => norm_num [rgpStep]
    | succ k => exact sub_pos.mpr (step_data k).2.1
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (mul_pos hL (sub_pos.mpr hpos)), ← div_le_iff₀' hn,
    div_eq_mul_one_div, step_telescope]
  linarith only [hpot N le_rfl, smooth_gap hL hd hl hz (x N)]

end

private theorem quadratic_data (L : ℝ) (hL : 0 < L) :
    let f : ℝ → ℝ := fun y => L * y^2 / 2
    let g : ℝ → ℝ := fun y => L * y
    ConvexOn ℝ Set.univ f ∧ (∀ y, HasGradientAt f (g y) y) ∧
    (∀ y w, ‖g y - g w‖ ≤ L * ‖y - w‖) ∧ (∀ y, f 0 ≤ f y) ∧ f 0 < f 1 ∧
    ∃ x : ℕ → ℝ, x 0 = 1 ∧
      (∀ k, x k = x 0 - (1 / L) • ∑ i ∈ Finset.range k, rgpTable i k • g (x i)) ∧
      ∀ N : ℕ, 0 < N → ENNReal.ofReal (2 - rgpStep N) =
        ENNReal.ofReal (‖g (x N)‖^2 / (L * (f (x 0) - f 0))) := by
  intro f g
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    convert (((hasDerivAt_id' x).pow 2).const_mul L).div_const (2 : ℝ) using 1
    unfold g
    ring
  let x : ℕ → ℝ := fun n => ∏ i ∈ Finset.range n, (1-rgpStep (i+1))
  have h0 : x 0 = 1 := by simp [x]
  have hx (k : ℕ) : x (k+1) = x k * (1-rgpStep (k+1)) := Finset.prod_range_succ _ _
  refine ⟨?_, fun y => ?_, ?_, ?_, ?_, x, h0, ?_, ?_⟩
  · apply MonotoneOn.convexOn_of_deriv convex_univ
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y _ w _ hyw
      rw [(hd y).deriv,(hd w).deriv]
      exact mul_le_mul_of_nonneg_left hyw hL.le
  · simpa using (hd y).hasGradientAt
  · intro y w
    unfold g
    rw [← mul_sub, norm_mul, Real.norm_eq_abs L, abs_of_pos hL]
  · intro y
    simp only [f, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div]
    positivity
  · simp [f,hL]
  · intro k
    induction k with
    | zero => simp
    | succ k ih =>
      unfold rgpTable at *
      rw [hx, Finset.sum_range_succ, smul_add, ← sub_sub, ← ih]
      simp only [smul_eq_mul, g]
      field_simp
  · intro N _
    have he (n : ℕ) : 2 * x n ^ 2 = 2 - rgpStep n := by
      induction n with
      | zero => norm_num [h0,rgpStep]
      | succ k ih =>
        rw [hx, mul_pow, ← mul_assoc, ih, sub_sq_comm]
        exact (step_data k).2.2
    rw [← he, h0, Real.norm_eq_abs, sq_abs]
    congr 1
    simp only [f,g,one_pow,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_one,zero_div,sub_zero]
    field_simp

theorem rgp_exact_bound (L : ℝ) (hL : 0 < L) (b : Bool) (N : ℕ) (hN : 0 < N) :
    performance rgpTable L b N = ENNReal.ofReal (2 - rgpStep N) := by
  apply le_antisymm
  · apply sSup_le
    rintro r (hr | ⟨_, d, _, hr⟩)
    · exact rgp_upper hL hr
    · exact rgp_upper hL hr
  · obtain ⟨hc,hd,hl,hz,hp,x,hx,hrec,he⟩ := quadratic_data L hL
    apply le_sSup
    left
    exact ⟨_,_,0,x,hc,hd,hl,hz,by rw [hx]; exact hp,fun k _ => hrec k,he N hN⟩

theorem rgp_quadratic_bound (L : ℝ) (hL : 0 < L) (b : Bool) :
    let f : ℝ → ℝ := fun y => L * y^2 / 2
    let g : ℝ → ℝ := fun y => L * y
    ConvexOn ℝ Set.univ f ∧ (∀ y, HasGradientAt f (g y) y) ∧
    (∀ y w, ‖g y - g w‖ ≤ L * ‖y - w‖) ∧ (∀ y, f 0 ≤ f y) ∧ f 0 < f 1 ∧
    ∃ x : ℕ → ℝ, x 0 = 1 ∧
      (∀ k, x k = x 0 - (1 / L) • ∑ i ∈ Finset.range k, rgpTable i k • g (x i)) ∧
      ∀ N : ℕ, 0 < N → performance rgpTable L b N =
        ENNReal.ofReal (‖g (x N)‖^2 / (L * (f (x 0) - f 0))) := by
  obtain ⟨hc,hd,hl,hz,hp,x,hx,hrec,he⟩ := quadratic_data L hL
  exact ⟨hc,hd,hl,hz,hp,x,hx,hrec,fun N hN =>
    (rgp_exact_bound L hL b N hN).trans (he N hN)⟩

theorem rgp_attainment_bound (L : ℝ) (hL : 0 < L) (b : Bool) :
    Tendsto (scaled rgpTable L b) atTop (𝓝 (ENNReal.ofReal (1/2))) ∧
    (⨅ β : ℕ → ℕ → ℝ, limsup (scaled β L b) atTop) = ENNReal.ofReal (1/2) := by
  have hs : Tendsto (fun i => rgpStep (i+1)) atTop (𝓝 2) :=
    rgp_steps_bound.2.2.comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun n : ℕ => (1/2 + stepSum n) / n) atTop (𝓝 2) := by
    have h := ((tendsto_const_nhds (x := (1/2:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).add hs.cesaro
    simpa only [stepSum,zero_add,div_eq_inv_mul,mul_add] using h
  have ht' := ENNReal.tendsto_ofReal (ht.inv₀ (by norm_num))
  rw [← one_div] at ht'
  have hc : Tendsto (scaled rgpTable L b) atTop (𝓝 (ENNReal.ofReal (1/2))) := by
    refine ht'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp only [scaled]
    rw [rgp_exact_bound L hL b n hn, ← step_telescope, inv_div, one_div, div_inv_eq_mul,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact ⟨hc,le_antisymm ((iInf_le _ rgpTable).trans hc.limsup_eq.le)
    (le_iInf fun β => anytime_bound β L hL b)⟩

end AccelerationGradientNorm
end
