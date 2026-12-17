module

public import AccelerationGradientNorm.Lemmas.RGP
public import AccelerationGradientNorm.Lemmas.Limits

public section
noncomputable section
open Filter
open scoped ENNReal Topology
namespace AccelerationGradientNorm

theorem one_step_proof (L : ℝ) (hL : 0 < L) (b : Bool) :
    (∀ β, ENNReal.ofReal (1/2) ≤ performance β L b 1) ∧
    performance rgpTable L b 1 = ENNReal.ofReal (1/2) := by
  constructor
  · intro β
    rcases le_or_gt (record β 1) (3/2) with h | h
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (plateau_bound β L hL b 1 (by decide))
      rw [le_div_iff₀ (by linarith [row_nonneg β 1] : 0 < record β 1 + 1/2)]
      linarith
    · have hz : record β 0 = 0 := by simp [record]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (crossing_bound β L hL b 0 (by linarith))
      simp only [hz, sub_zero, zero_add]
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1/2)]
      change (1:ℝ)/2 * (1/2) ≤ (record β 1 - 1)^2
      nlinarith [sq_nonneg (record β 1 - 3/2)]
  · rw [rgp_exact_bound L hL b 1 (by decide)]
    have hs : Real.sqrt 9 = 3 := by
      rw [show (9:ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [rgpStep,hs]

theorem displacement_proof (β : ℕ → ℕ → ℝ) (L C p : ℝ) (hL : 0 < L) (hC : 0 < C)
    (hp : 0 < p) (b : Bool) (m : ℕ) (hm : 0 < m)
    (h : performance β L b m ≤ ENNReal.ofReal (C / ((m:ℝ)+1)^p)) :
    ((m:ℝ)+1)^p / C - 1/2 ≤ record β m := by
  have hd : 0 < ((m:ℝ)+1)^p :=
    zero_lt_one.trans_le (Real.one_le_rpow (by simp) hp.le)
  have hx := (ENNReal.ofReal_le_ofReal_iff (div_pos hC hd).le).mp
    ((plateau_bound β L hL b m hm).trans h)
  rw [div_le_div_iff₀ (by linarith [row_nonneg β m] : 0 < record β m + 1/2) hd] at hx
  rw [sub_le_iff_le_add, div_le_iff₀ hC]
  linarith

theorem rgp_identities_proof :
    (∀ n, 2 * ∏ i ∈ Finset.range n, (1 - rgpStep (i+1))^2 = 2 - rgpStep n) ∧
    Tendsto (fun n : ℕ => (1/2 + ∑ i ∈ Finset.range n, rgpStep (i+1)) / n) atTop (𝓝 2) ∧
    Tendsto (fun n : ℕ => (n:ℝ) * (2 - rgpStep n)) atTop (𝓝 (1/2)) := by
  have hs : Tendsto (fun i => rgpStep (i+1)) atTop (𝓝 2) :=
    rgp_steps_bound.2.2.comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun n : ℕ =>
      (1/2 + ∑ i ∈ Finset.range n, rgpStep (i+1)) / n) atTop (𝓝 2) := by
    have h := ((tendsto_const_nhds (x := (1/2:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).add hs.cesaro
    simpa only [zero_add,div_eq_inv_mul,mul_add] using h
  refine ⟨?_,ht,?_⟩
  · intro n
    induction n with
    | zero => simp [rgpStep]
    | succ k ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ih, ← (step_data k).2.2]
      ring
  · have hi := ht.inv₀ (by norm_num)
    rw [← one_div] at hi
    refine hi.congr' (Eventually.of_forall fun n => ?_)
    rw [← rgp_steps_bound.2.1 n, inv_div, one_div, div_inv_eq_mul]

end AccelerationGradientNorm
end
