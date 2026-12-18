module

public import AccelerationGradientNorm.Lemmas.Selector
public import AccelerationGradientNorm.Lemmas.Transfer
public import AccelerationGradientNorm.Lemmas.Endpoint
public import AccelerationGradientNorm.Lemmas.Identities

public section
noncomputable section
open Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace AccelerationGradientNorm.OG

open Schedule

theorem endpoint_rate (L : ℝ) (hL : 0 < L) : Rate table L 4 2 := bound L hL

theorem sparse_acceleration_bound (L : ℝ) (hL : 0 < L) :
    (∃ β : ℕ → ℕ → ℝ,
      β = dyadic ∧ (∀ j : ℕ, let n : ℕ := 2^(j+1) - 1;
        performance β L false n ≤ ENNReal.ofReal (16 / ((n:ℝ)+3)^2)) ∧
      liminf (scaled β L false) atTop = 0 ∧ limsup (scaled β L false) atTop = ⊤) ∧
    (⨅ β : ℕ → ℕ → ℝ, liminf (scaled β L false) atTop) = 0 := by
  obtain ⟨β,eq,hβ⟩ := explicit_epochs L 4 2 hL (by norm_num) (by norm_num)
    table (endpoint_rate L hL) (fun j => 2^j) (fun j => ⟨Nat.one_le_pow j 2 (by decide),le_rfl⟩)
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
  refine ⟨⟨β, eq, hrate, hz, ?_⟩, le_antisymm ((iInf_le _ β).trans hz.le) bot_le⟩
  rcases tradeoff_bound β L hL false with h | ⟨γ,_,_,hpos,hlim⟩
  · exact h
  · exact False.elim ((ENNReal.ofReal_pos.mpr hpos).not_ge (hlim.trans hz.le))

theorem density_spikes (L : ℝ) (hL : 0 < L) (ω : ℕ → ℝ) (hm : Monotone ω)
    (hw : ∀ n, 1 ≤ ω n) (ht : Tendsto ω atTop atTop) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), β = blocks (lengths 4 2 ω) ∧ lowerDensity S = 1 ∧
      (∀ n ∈ S, 0 < n ∧ record β n = record β (n-1) ∧
        performance β L false n ≤ ENNReal.ofReal (ω n / (n:ℝ)^2)) ∧
      (∀ k : ℕ, ENNReal.ofReal (1/2) ≤ performance β L false (2^k)) ∧
      Tendsto (fun k : ℕ => scaled β L false (2^k)) atTop (𝓝 ⊤) := by
  obtain ⟨β,S,eq,hS,hfirst,hgood⟩ := explicit_density L 4 2 hL (by norm_num) (by norm_num)
    table (endpoint_rate L hL) ω hm hw ht
  simp only [Real.rpow_two] at hgood
  have spike (k : ℕ) : ENNReal.ofReal (1/2) ≤ performance β L false (2^k) := by
    obtain ⟨a,ha⟩ := hfirst k
    exact ((one_step_proof L hL false).1 a).trans ha
  refine ⟨β,S,eq,hS,hgood,spike,?_⟩
  have hu : Tendsto (fun k : ℕ => (2:ℝ)^k * (1/2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const (by norm_num)
  refine tendsto_nhds_top_mono (ENNReal.tendsto_ofReal_atTop.comp hu) ?_
  filter_upwards with k
  simp only [Function.comp_apply, ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2^k)]
  unfold scaled
  rw [← ENNReal.ofReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_right (spike k) _

/-- Application of Theorem 11(ii) with the finite rate proved in OG. -/
theorem fixed_acceleration (L r : ℝ) (hL : 0 < L) (hr : 0 < r) (hr' : r < 1) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), β = blocks (fun k => ⌈(1-r)/(1+r) * 2^k⌉₊) ∧ lowerDensity S = r ∧
      limsup (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^2) * performance β L false n)
        (atTop ⊓ Filter.principal S) ≤ ENNReal.ofReal (16 * ((1+r)/(1-r))^2) := by
  have h := explicit_fixed L 4 2 hL (by norm_num) (by norm_num)
    table (endpoint_rate L hL) r hr hr'
  simp only [Real.rpow_two, show (4:ℝ) * 2^2 = 16 by norm_num] at h
  exact h

/-- Section 4 for L > 0 with the logarithmic weight and scaled convergence on the good set. -/
theorem logarithmic_restarts_proof (L : ℝ) (hL : 0 < L) :
    ∃ (β : ℕ → ℕ → ℝ) (S : Set ℕ), β = blocks (lengths 4 2 (fun n => 1 + Real.log n)) ∧ lowerDensity S = 1 ∧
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
  obtain ⟨β,S,eq,hS,hgood,spike,hdiv⟩ := density_spikes L hL ω hm hw ht
  refine ⟨β,S,eq,hS,hgood,?_,spike,hdiv⟩
  have hlog : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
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

theorem best64 (L : ℝ) (hL : 0 < L) :
    ∃ sel : ℕ → ℕ, (∀ n, sel n ≤ n) ∧
      ∀ n : ℕ, 0 < n → bestPerformance dyadic L n ≤ performance dyadic L false (sel n) ∧
        performance dyadic L false (sel n) ≤ ENNReal.ofReal (64 / ((n:ℝ)+1)^2) := by
  obtain ⟨β,sel,heq,hs,hb⟩ := explicit_best L 4 2 hL (by norm_num) (by norm_num) table (endpoint_rate L hL)
  subst β
  exact ⟨sel,hs,by norm_num [Real.rpow_two] at hb; exact hb⟩

end AccelerationGradientNorm.OG
end
