module

public import AccelerationGradientNorm.Lemmas.Embedding

public section
noncomputable section
open Filter
open scoped ENNReal Topology
namespace AccelerationGradientNorm

namespace Schedule

theorem explicit_best (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (A₀ : ℕ → ℕ → ℕ → ℝ) (h : Rate A₀ L C p) :
    ∃ (β : ℕ → ℕ → ℝ) (sel : ℕ → ℕ), β = rows A₀ (fun k => 2^k) ∧ (∀ n, sel n ≤ n) ∧
      ∀ n : ℕ, 0 < n → bestPerformance β L n ≤ performance β L false (sel n) ∧
        performance β L false (sel n) ≤ ENNReal.ofReal (C * (4:ℝ)^p / ((n:ℝ)+1)^p) := by
  obtain ⟨β,eq,hβ⟩ := explicit_epochs L C p hL hC hp A₀ h (fun k => 2^k)
    (fun k => ⟨Nat.one_le_pow k 2 (by decide),le_rfl⟩)
  let sel (n : ℕ) := 2 ^ Nat.log 2 (n+1) - 1
  have hs (n : ℕ) : sel n ≤ n := by
    have hpow := Nat.pow_log_le_self 2 (show n+1 ≠ 0 by omega)
    unfold sel
    omega
  refine ⟨β,sel,eq,hs,fun n hn => ⟨best_le_selected β L n (sel n) (hs n), ?_⟩⟩
  have hpos : 1 ≤ Nat.log 2 (n+1) := Nat.le_log_of_pow_le (by decide) (by simp; omega)
  let k := Nat.log 2 (n+1) - 1
  have hk : Nat.log 2 (n+1) = k+1 := by unfold k; omega
  have he : sel n = 2^(k+1) - 1 := by unfold sel; rw [hk]
  have hpow : 0 < (2:ℕ)^k := by positivity
  refine (hβ k (sel n) (by rw [he, pow_succ]; omega)
    (by rw [he, pow_succ]; omega)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1)
  rw [hk, pow_succ, pow_succ] at hlt
  have hle : (n:ℝ) + 1 ≤ 4 * (((2^k:ℕ):ℝ) + 1) := by
    exact_mod_cast (show n + 1 ≤ 4 * (2^k + 1) by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc,
    ← Real.mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle hp.le) hC.le

end Schedule

theorem transfer_best_bound (L C p : ℝ) (hL : 0 < L) (hC : 0 < C) (hp : 0 < p)
    (h : HasEndpoints L C p) :
    ∃ (β : ℕ → ℕ → ℝ) (sel : ℕ → ℕ), (∀ n, sel n ≤ n) ∧
      ∀ n : ℕ, 0 < n → bestPerformance β L n ≤ performance β L false (sel n) ∧
        performance β L false (sel n) ≤ ENNReal.ofReal (C * (4:ℝ)^p / ((n:ℝ)+1)^p) := by
  obtain ⟨A,ha⟩ := Schedule.pick h
  obtain ⟨β,sel,_,hs⟩ := Schedule.explicit_best L C p hL hC hp A ha
  exact ⟨β,sel,hs⟩

end AccelerationGradientNorm
end
