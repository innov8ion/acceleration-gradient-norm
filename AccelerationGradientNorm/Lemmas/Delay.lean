module

public import AccelerationGradientNorm.Lemmas.Identities
public import AccelerationGradientNorm.Lemmas.Embedding

public section
noncomputable section
open Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace AccelerationGradientNorm.OG

@[expose] def clock (n : ℕ) := n - Nat.sqrt n
@[expose] def speed (i : ℕ) : ℝ :=
  if clock (i+1) = clock i then 0 else rgpStep (clock i+1)
@[expose] def delayed (i _ : ℕ) := speed i

lemma tick (i : ℕ) : clock (i+1) = clock i ∨ clock (i+1) = clock i + 1 := by
  have hs : (i+1).sqrt ≤ i.sqrt+1 := Nat.sqrt_succ_le_succ_sqrt i
  have hl : i.sqrt ≤ (i+1).sqrt := Nat.sqrt_le_sqrt (Nat.le_succ i)
  unfold clock
  omega

theorem paused (k : ℕ) : speed (k*k+k+k) = 0 := by
  have a : Nat.sqrt (k*k+k+k) = k := by rw [add_assoc]; exact Nat.sqrt_add_eq k le_rfl
  have b : Nat.sqrt (k*k+k+k+1) = k+1 := by
    rw [show k*k+k+k+1 = (k+1)*(k+1) by ring, Nat.sqrt_eq]
  simp only [speed,clock,a,b]
  rw [ite_eq_left_iff]
  omega

theorem elapsed : Tendsto clock atTop atTop ∧
    Tendsto (fun n : ℕ => (n:ℝ) / clock n) atTop (𝓝 1) := by
  have hs : Tendsto Nat.sqrt atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (k*k)] with i hi
    exact Nat.le_sqrt.mpr hi
  have hc : Tendsto clock atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [hs.eventually (eventually_ge_atTop (k+2))] with n hn
    unfold clock
    have h : k+n.sqrt ≤ n := by nlinarith [Nat.sqrt_le n]
    omega
  have h0 : Tendsto (fun n : ℕ => (n.sqrt:ℝ) / n) atTop (𝓝 0) := by
    have hu := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards with n; positivity
    filter_upwards [hs.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with n hn h
    simp only [Function.comp_apply] at *
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast Nat.sqrt_le n
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).sub h0).inv₀ (by norm_num)
  rw [sub_zero,inv_one] at ht
  refine ⟨hc,ht.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [clock, Nat.cast_sub (Nat.sqrt_le_self n)]
  rw [← div_self (by positivity : (n:ℝ) ≠ 0), ← sub_div, inv_div]

theorem increment (i : ℕ) :
    record delayed (i+1) - record delayed i = speed i := by
  have h : Monotone (fun n => ∑ j ∈ Finset.range n, speed j) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [Finset.sum_range_succ]
    apply le_add_of_nonneg_right
    unfold speed
    split
    · exact le_rfl
    exact le_trans zero_le_one (rgp_steps_bound.1 _).1.le
  have he (n : ℕ) : record delayed n = ∑ j ∈ Finset.range n, speed j := by
    refine le_antisymm (Finset.sup'_le _ _ ?_)
      (Finset.le_sup' (fun k => ∑ j ∈ Finset.range k, speed j) (Finset.mem_range.mpr (by omega)))
    intro j hj
    exact h (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  rw [he,he,Finset.sum_range_succ,add_sub_cancel_left]

private lemma reproduce {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ} {n : ℕ} {r : ℝ≥0∞} (hr : realizes E delayed L n r) :
    realizes E rgpTable L (clock n) r := by
  obtain ⟨f,g,z,x,hc,hg,hl,hz,h0,hx,hr⟩ := hr
  obtain ⟨y,hy,hy'⟩ := trajectory_exists rgpTable g (x 0) L
  have he (k : ℕ) (hk : k ≤ n) : x k = y (clock k) := by
    induction k with
    | zero => simpa [clock] using hy.symm
    | succ k ih =>
      have ex : x (k+1) = x k - (1/L) • (speed k • g (x k)) := by
        conv => lhs; rw [hx _ hk,Finset.sum_range_succ,smul_add,← sub_sub]
        exact congrArg (fun a => a - (1/L) • (speed k • g (x k))) (hx k (by omega)).symm
      rw [ex,ih (by omega)]
      rcases tick k with h|h
      · simp [speed,h]
      have e : speed k = rgpStep (clock k+1) := by simp [speed,h]
      rw [e,h,hy' (clock k+1),Finset.sum_range_succ,smul_add,← sub_sub]
      exact congrArg (fun a => a - (1/L) • (rgpStep (clock k+1) • g (y (clock k)))) (hy' _)
  exact ⟨f,g,z,y,hc,hg,hl,hz,by rwa [hy],fun i _ => by rw [hy]; exact hy' i,
    by rw [hy,← he n le_rfl]; exact hr⟩

theorem optimal_irregular (L : ℝ) (hL : 0 < L) (b : Bool) :
    limsup (scaled delayed L b) atTop = ENNReal.ofReal (1/2) ∧
    ¬ ∃ a : ℝ, Tendsto (fun n => record delayed (n+1) - record delayed n) atTop (𝓝 a) := by
  have hle (n : ℕ) : performance delayed L b n ≤ performance rgpTable L b (clock n) := by
    apply sSup_le_sSup
    rintro r (hr | ⟨hb,d,hd,hr⟩)
    · exact Or.inl (reproduce hr)
    · exact Or.inr ⟨hb,d,hd,reproduce hr⟩
  have ht := ENNReal.tendsto_ofReal (elapsed.2.mul (rgp_identities_proof.2.2.comp elapsed.1))
  rw [one_mul] at ht
  have hlim : limsup (scaled delayed L b) atTop = ENNReal.ofReal (1/2) := by
    refine le_antisymm (le_trans (limsup_le_limsup ?_) ht.limsup_eq.le) (anytime_bound delayed L hL b)
    filter_upwards [elapsed.1.eventually (eventually_gt_atTop 0)] with n hn
    simp only [Function.comp_apply]
    unfold scaled
    refine (mul_le_mul_right (hle n) _).trans ?_
    rw [rgp_exact_bound L hL b _ hn, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (congrArg ENNReal.ofReal (by field_simp))
  refine ⟨hlim,?_⟩
  rintro ⟨a,ha⟩
  have ht0 : Tendsto (fun k : ℕ => k*k+k+k) atTop atTop :=
    tendsto_atTop_mono (fun k => by dsimp; omega) tendsto_id
  have ea : a = 0 := tendsto_nhds_unique (ha.comp ht0) (tendsto_const_nhds.congr'
    (Eventually.of_forall fun k => by simp [increment,paused]))
  have ht1 : Tendsto (fun k : ℕ => k*k+1) atTop atTop :=
    tendsto_atTop_mono (fun k => by dsimp; nlinarith) tendsto_id
  have h : 1 ≤ a := by
    apply ge_of_tendsto (ha.comp ht1)
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp only [Function.comp_apply,increment,speed]
    have e : clock (k*k+1+1) ≠ clock (k*k+1) := by
      unfold clock
      rw [add_assoc, Nat.sqrt_add_eq k (show 1+1 ≤ k+k by omega),
        Nat.sqrt_add_eq k (show 1 ≤ k+k by omega)]
      have : k ≤ k*k := by nlinarith
      omega
    rw [ite_eq_right e]
    exact (rgp_steps_bound.1 _).1.le
  linarith

end AccelerationGradientNorm.OG
end
