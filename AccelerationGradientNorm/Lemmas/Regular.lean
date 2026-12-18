module

public import AccelerationGradientNorm.Lemmas.RGP
public import AccelerationGradientNorm.Lemmas.Methods

public section
noncomputable section
open Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace AccelerationGradientNorm.OG

@[expose] def unitGD (_ _ : ℕ) : ℝ := 1

theorem unit_record (n : ℕ) : record unitGD n = n := by
  unfold unitGD
  simpa using (gd_records_proof (fun _ => 1) (fun _ => zero_lt_one)).1 n

private lemma unit_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ) (hL : 0 < L) (n : ℕ)
    {r : ℝ≥0∞} (h : realizes E unitGD L n r) :
    r ≤ ENNReal.ofReal (1/((n:ℝ)+1/2)) := by
  obtain ⟨f,g,z,x,hc,hg,hl,hz,h0,hx,rfl⟩ := h
  have step (i : ℕ) (hi : i < n) :
      ‖g (x (i+1))‖^2 ≤ ‖g (x i)‖^2 ∧
      ‖g (x (i+1))‖^2 ≤ L * (f (x i) - f (x (i+1))) := by
    have e : x (i+1) = x i - (1/L) • g (x i) := by
      conv => lhs; rw [hx _ hi,Finset.sum_range_succ,smul_add,← sub_sub]
      simpa [unitGD] using congrArg (fun a => a - (1/L) • g (x i)) (hx i hi.le).symm
    have a := smooth_interpolation hL hc hg hl (x i) (x (i+1))
    have b := smooth_interpolation hL hc hg hl (x (i+1)) (x i)
    have hsub : x i - x (i+1) = (1/L) • g (x i) := by rw [e,sub_sub_cancel]
    rw [norm_sub_sq_real,hsub,real_inner_smul_right,real_inner_comm (g (x (i+1))) (g (x i)),
      mul_sub,← mul_assoc, mul_one_div_cancel hL.ne',one_mul] at a
    rw [norm_sub_rev, ← neg_sub (x i),hsub,inner_neg_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,sub_neg_eq_add,mul_add,← mul_assoc,
      mul_one_div_cancel hL.ne',one_mul] at b
    constructor <;> linarith [sq_nonneg ‖g (x i) - g (x (i+1))‖]
  have total (i : ℕ) (hi : i ≤ n) :
      (i:ℝ)*‖g (x i)‖^2 ≤ L*(f (x 0)-f (x i)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨hm,hf⟩ := step i hi
      rw [Nat.cast_succ]
      linarith [ih (by omega),mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) i)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_div_iff₀ (mul_pos hL (sub_pos.mpr h0)) (by positivity)]
  linarith [total n le_rfl, smooth_gap hL hg hl hz (x n)]

theorem unit_exact (L : ℝ) (hL : 0 < L) (b : Bool) (n : ℕ) (hn : 0 < n) :
    performance unitGD L b n = ENNReal.ofReal (1/((n:ℝ)+1/2)) := by
  refine le_antisymm (sSup_le ?_) (by simpa only [unit_record] using plateau_bound unitGD L hL b n hn)
  rintro r (hr | ⟨_,d,hd,hr⟩) <;> exact unit_bound L hL n hr

theorem regular_suboptimal (L : ℝ) (hL : 0 < L) (b : Bool) :
    Tendsto (fun n : ℕ => record unitGD n / n) atTop (𝓝 1) ∧
    Tendsto (fun n => record unitGD (n+1) - record unitGD n) atTop (𝓝 1) ∧
    Tendsto (scaled unitGD L b) atTop (𝓝 (ENNReal.ofReal 1)) ∧ 1 / root 1 < 1/2 := by
  refine ⟨?_,?_,?_,root_comparison.2.2.2 1 (by norm_num)⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [unit_record,hn.ne']
  · simp [unit_record]
  have ht := ENNReal.tendsto_ofReal
    (((tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (1/2:ℝ))).inv₀ (by norm_num))
  rw [add_zero, inv_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [scaled,unit_exact L hL b n hn, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
    (Nat.cast_nonneg (α := ℝ) n)]
  congr 1
  field_simp

@[expose] def edge (_ _ : ℕ) : ℝ := 2

theorem regular_unbounded (L : ℝ) (hL : 0 < L) (b : Bool) :
    Tendsto (fun n : ℕ => record edge n / n) atTop (𝓝 2) ∧
    (∀ n, record edge (n+1)-record edge n = 2) ∧
    Tendsto (scaled edge L b) atTop (𝓝 ⊤) := by
  obtain ⟨_,hi,ha⟩ := gd_records_proof (fun _ => 2) (by intro; norm_num)
  refine ⟨ha 2 tendsto_const_nhds,hi,?_⟩
  have hv (n : ℕ) : ENNReal.ofReal 2 ≤ performance edge L b n := by
    unfold performance
    apply le_sSup
    left
    obtain ⟨hc,hg,hl,hz,h0,_⟩ := rgp_quadratic_bound L hL b
    let x (i : ℕ) : ℝ := (-1)^i
    refine ⟨fun y => L*y^2/2,fun y => L*y,0,x,hc,hg,hl,hz,by simpa [x] using h0,?_,?_⟩
    · intro k hk
      clear hk
      change x k = x 0 - (1/L) * ∑ i ∈ Finset.range k, (2:ℝ) * (L*x i)
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ,mul_add,← sub_sub,← ih,
          show x (k+1) = -x k by simp [x,pow_succ]]
        field_simp
        ring
    · have hs : x n ^ 2 = 1 := by
        unfold x
        rw [← pow_mul,Nat.mul_comm,pow_mul]
        norm_num
      rw [Real.norm_eq_abs,sq_abs,mul_pow,hs]
      congr 1
      norm_num [x]
      field_simp
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num)
  refine tendsto_nhds_top_mono (ENNReal.tendsto_ofReal_atTop.comp ht) ?_
  filter_upwards with n
  simp only [Function.comp_apply, ENNReal.ofReal_mul (Nat.cast_nonneg (α := ℝ) n),
    ENNReal.ofReal_natCast,scaled]
  exact mul_le_mul_right (hv n) _

end AccelerationGradientNorm.OG
end
