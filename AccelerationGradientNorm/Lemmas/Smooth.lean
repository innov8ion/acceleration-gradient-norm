module

public import AccelerationGradientNorm.Lemmas.Limits

public section
noncomputable section
open Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace AccelerationGradientNorm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {g : E → E} {L : ℝ}

private theorem along (hd : ∀ y, HasGradientAt f (g y) y) (x v : E) (t : ℝ) :
    HasDerivAt (fun u : ℝ => f (u • v + x)) ⟪g (t • v + x), v⟫ t := by
  have he : HasDerivAt (fun u : ℝ => u • v + x) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).add_const x
  exact (hd _).hasFDerivAt.comp_hasDerivAt t he

private theorem tangent (hc : ConvexOn ℝ Set.univ f) (hd : ∀ y, HasGradientAt f (g y) y) (x y : E) :
    ⟪g x, y - x⟫ ≤ f y - f x := by
  have h := hc.comp_affineMap (AffineMap.lineMap (k := ℝ) x y)
  have hd' : HasDerivAt (f ∘ AffineMap.lineMap (k := ℝ) x y) ⟪g x, y-x⟫ 0 := by
    simpa only [Function.comp_def, AffineMap.lineMap_apply_module', zero_smul, zero_add]
      using along hd x (y-x) 0
  simpa [slope_def_field] using h.le_slope_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _)
    zero_lt_one hd'

private theorem descent (hd : ∀ y, HasGradientAt f (g y) y)
    (hl : ∀ x y, ‖g x - g y‖ ≤ L * ‖x-y‖) (x v : E) :
    f (v+x) ≤ f x + ⟪g x,v⟫ + L * ‖v‖^2 / 2 := by
  let F (t : ℝ) := t * ⟪g x,v⟫ + t^2 * (L * ‖v‖^2 / 2) - f (t • v + x)
  let d (t : ℝ) := ⟪g x,v⟫ + t * L * ‖v‖^2 - ⟪g (t • v + x), v⟫
  have der (t : ℝ) : HasDerivAt F (d t) t := by
    have h := (((hasDerivAt_id' t).mul_const ⟪g x,v⟫).add
      (((hasDerivAt_id' t).pow 2).mul_const (L * ‖v‖^2 / 2))).sub (along hd x v t)
    convert h using 1
    unfold d
    ring
  have hm : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (fun t _ => (der t).continuousAt.continuousWithinAt)
      (fun t _ => (der t).hasDerivWithinAt) ?_
    intro t ht
    have ht0 : 0 ≤ t := interior_subset ht
    have k := hl (t • v + x) x
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at k
    have a := (le_abs_self _).trans (abs_real_inner_le_norm (g (t • v + x) - g x) v)
    rw [inner_sub_left] at a
    unfold d
    linarith [mul_le_mul_of_nonneg_right k (norm_nonneg v)]
  have h := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
  simp [F] at h
  linarith

theorem smooth_interpolation (hL : 0 < L) (hc : ConvexOn ℝ Set.univ f)
    (hd : ∀ y, HasGradientAt f (g y) y)
    (hl : ∀ x y, ‖g x - g y‖ ≤ L * ‖x-y‖) (x y : E) :
    ‖g x - g y‖^2 / 2 ≤ L * (f x - f y - ⟪g y, x-y⟫) := by
  let v := (-1/L) • (g x - g y)
  have t := tangent hc hd y (v+x)
  rw [add_sub_assoc, inner_add_right] at t
  have u := descent hd hl x v
  have h : 0 ≤ f x - f y - ⟪g y, x-y⟫ + ⟪g x - g y,v⟫ + L * ‖v‖^2 / 2 := by
    rw [inner_sub_left]
    linarith
  unfold v at h
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  field_simp at h
  linarith

theorem smooth_gap (hL : 0 < L) (hd : ∀ y, HasGradientAt f (g y) y)
    (hl : ∀ x y, ‖g x - g y‖ ≤ L * ‖x-y‖) {z : E} (hz : ∀ y, f z ≤ f y) (x : E) :
    ‖g x‖^2 / 2 ≤ L * (f x - f z) := by
  let v := (-1/L) • g x
  have ht := (hz (v+x)).trans (descent hd hl x v)
  unfold v at ht
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs] at ht
  field_simp at ht
  linarith

end AccelerationGradientNorm
end
