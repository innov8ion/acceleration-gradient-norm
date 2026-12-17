module

public import AccelerationGradientNorm.Lemmas.Selector
public import AccelerationGradientNorm.Lemmas.Transfer
public import AccelerationGradientNorm.Lemmas.Endpoint

public section
noncomputable section
open Filter
open scoped ENNReal Topology
namespace AccelerationGradientNorm

theorem density_one_bound (L : ℝ) (hL : 0 < L) (ω : ℕ → ℝ) (hm : Monotone ω)
    (hw : ∀ n, 1 ≤ ω n) (ht : Tendsto ω atTop atTop) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = 1 ∧
      ∀ n ∈ S, 0 < n ∧ performance β L false n ≤ ENNReal.ofReal (ω n / (n:ℝ)^2) := by
  simpa only [Real.rpow_two] using
    transfer_one_bound L 4 2 hL (by norm_num) (by norm_num)
      (finite_acceleration_bound L hL) ω hm hw ht

theorem best_so_far_bound (L : ℝ) (hL : 0 < L) :
    ∃ (β : ℕ → ℕ → ℝ) (sel : ℕ → ℕ), (∀ n, sel n ≤ n) ∧
      ∀ n : ℕ, 0 < n → bestPerformance β L n ≤ performance β L false (sel n) ∧
        performance β L false (sel n) ≤ ENNReal.ofReal (64 / ((n:ℝ)+1)^2) := by
  have h := transfer_best_bound L 4 2 hL (by norm_num) (by norm_num)
    (finite_acceleration_bound L hL)
  norm_num [Real.rpow_two] at h
  exact h

theorem sparse_acceleration_bound (L : ℝ) (hL : 0 < L) :
    (∃ β : ℕ → ℕ → ℝ,
      (∀ j : ℕ, let n : ℕ := 2^(j+1) - 1;
        performance β L false n ≤ ENNReal.ofReal (16 / ((n:ℝ)+3)^2)) ∧
      liminf (scaled β L false) atTop = 0 ∧ limsup (scaled β L false) atTop = ⊤) ∧
    (⨅ β : ℕ → ℕ → ℝ, liminf (scaled β L false) atTop) = 0 := by
  obtain ⟨β,hβ⟩ := embed_epochs L 4 2 hL (by norm_num) (by norm_num)
    (finite_acceleration_bound L hL) (fun j => 2^j) (fun j => ⟨Nat.one_le_pow j 2 (by decide),le_rfl⟩)
  let n (j : ℕ) := 2^(j+1) - 1
  have hrate (j : ℕ) : performance β L false (n j) ≤
      ENNReal.ofReal (16 / ((n j:ℝ)+3)^2) := by
    have hpow : 0 < (2:ℕ)^j := by positivity
    refine (hβ j (n j) (by unfold n; rw [pow_succ]; omega)
      (by unfold n; rw [pow_succ]; omega)).trans ?_
    have he : (n j:ℝ)+3 = 2 * (((2^j:ℕ):ℝ)+1) := by
      exact_mod_cast (show n j + 3 = 2 * (2^j + 1) by unfold n; rw [pow_succ]; omega)
    rw [Real.rpow_two, he]
    apply ENNReal.ofReal_le_ofReal
    field_simp
    norm_num
  have ht : Tendsto n atTop atTop := by
    refine tendsto_atTop_mono (f := fun j : ℕ => 2^j) ?_
      (tendsto_pow_atTop_atTop_of_one_lt (by decide))
    intro j
    have hpow : 0 < (2:ℕ)^j := by positivity
    unfold n
    rw [pow_succ]
    omega
  have hz : liminf (scaled β L false) atTop = 0 := by
    have hu : Tendsto (fun j => (n j:ℝ)+3) atTop atTop :=
      tendsto_atTop_mono (fun j => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 3))
        (tendsto_natCast_atTop_atTop.comp ht)
    have hv := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (16:ℝ))).div_atTop hu)
    rw [ENNReal.ofReal_zero] at hv
    refine le_antisymm (liminf_le_of_le (by isBoundedDefault) ?_) bot_le
    intro a ha
    apply ge_of_tendsto hv
    filter_upwards [ht.eventually ha] with j hj
    refine hj.trans ?_
    unfold scaled
    refine (mul_le_mul_right (hrate j) _).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    field_simp
    linarith
  refine ⟨⟨β, hrate, hz, ?_⟩, le_antisymm ((iInf_le _ β).trans hz.le) bot_le⟩
  rcases tradeoff_bound β L hL false with h | ⟨γ,_,_,hpos,hlim⟩
  · exact h
  · exact False.elim ((ENNReal.ofReal_pos.mpr hpos).not_ge (hlim.trans hz.le))

end AccelerationGradientNorm
end
