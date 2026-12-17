module

public import AccelerationGradientNorm.Lemmas.Transfer
public import AccelerationGradientNorm.Lemmas.Applications
public import AccelerationGradientNorm.Lemmas.Identities

public section
noncomputable section
open Filter
open scoped ENNReal Topology
namespace AccelerationGradientNorm

theorem logarithmic_restarts_proof (L : ℝ) (hL : 0 < L) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), lowerDensity S = 1 ∧
      (∀ n ∈ S, 0 < n ∧ record β n = record β (n-1) ∧
        performance β L false n ≤ ENNReal.ofReal ((1 + Real.log n) / (n:ℝ)^2)) ∧
      Tendsto (scaled β L false) (atTop ⊓ Filter.principal S) (𝓝 0) ∧
      (∀ k : ℕ, ENNReal.ofReal (1/2) ≤ performance β L false (2^k)) ∧
      Tendsto (fun k : ℕ => scaled β L false (2^k)) atTop (𝓝 ⊤) := by
  let ω (n : ℕ) := 1 + Real.log n
  have hm : Monotone ω := by
    intro i j hij
    unfold ω
    apply add_le_add_right
    rcases Nat.eq_zero_or_pos i with h | h
    · subst i
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact le_rfl
      simpa using Real.log_nonneg (show 1 ≤ (j:ℝ) by exact_mod_cast hj)
    exact Real.log_le_log (by positivity) (by exact_mod_cast hij)
  have hw (n : ℕ) : 1 ≤ ω n := by simpa [ω] using hm (Nat.zero_le n)
  have ht : Tendsto ω atTop atTop := tendsto_atTop_mono
    (fun n => le_add_of_nonneg_left zero_le_one)
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨β,S,hS,hfirst,hgood⟩ := transfer_restarts L 4 2 hL (by norm_num) (by norm_num)
    (finite_acceleration_bound L hL) ω hm hw ht
  simp only [Real.rpow_two] at hgood
  have spike (k : ℕ) : ENNReal.ofReal (1/2) ≤ performance β L false (2^k) := by
    obtain ⟨a,ha⟩ := hfirst k
    exact ((one_step_proof L hL false).1 a).trans ha
  refine ⟨β,S,hS,hgood,?_,spike,?_⟩
  · have hlog : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hu := ENNReal.tendsto_ofReal ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).add hlog)
    rw [add_zero, ENNReal.ofReal_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hu.mono_left inf_le_left) (Eventually.of_forall fun _ => zero_le) ?_
    rw [eventually_inf_principal]
    filter_upwards with n hn
    obtain ⟨hn,_,hb⟩ := hgood n hn
    unfold scaled
    refine (mul_le_mul_right hb _).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold ω
    rw [← add_div]
    exact le_of_eq (by field_simp)
  · have hu : Tendsto (fun k : ℕ => (2:ℝ)^k * (1/2)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const (by norm_num)
    refine tendsto_nhds_top_mono (ENNReal.tendsto_ofReal_atTop.comp hu) ?_
    filter_upwards with k
    simp only [Function.comp_apply, ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2^k)]
    unfold scaled
    rw [← ENNReal.ofReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_right (spike k) _

end AccelerationGradientNorm
end
