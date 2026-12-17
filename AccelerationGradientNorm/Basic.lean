module

public import AccelerationGradientNorm.Defs

public section
open scoped ENNReal
namespace AccelerationGradientNorm

/-- With zero coefficients, L = 1, f(x) = x²/2 and x₀ = 1, every horizon
realizes ratio 2. This witnesses the input class, not a finite limsup. -/
theorem sanity (N : ℕ) : (0 : ℝ) < 1 ∧ realizes ℝ (fun _ _ => 0) 1 N 2 := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => y^2 / 2) x x := by
    simpa using ((hasDerivAt_id' x).pow 2).div_const (2 : ℝ)
  refine ⟨one_pos, fun y => y^2 / 2, id, 0, fun _ => 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply MonotoneOn.convexOn_of_deriv convex_univ
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro x _ y _ h
      simpa only [(hd x).deriv, (hd y).deriv] using h
  · intro y
    simpa using (hd y).hasGradientAt
  · simp
  · intro y
    simp only [zero_pow (by decide : 2 ≠ 0), zero_div]
    positivity
  · norm_num
  · simp
  · norm_num

open Filter in
/-- Theorem 6 allows ω(n) = n + 1 at every index, including zero. -/
theorem sanity_weight :
    Monotone (fun n : ℕ => (n : ℝ) + 1) ∧ (∀ n : ℕ, 1 ≤ (n : ℝ) + 1) ∧
      Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
  refine ⟨fun i j h => by simpa using (Nat.cast_le (α := ℝ)).mpr h,
    fun n => by simp, tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop⟩
  exact le_add_of_nonneg_right zero_le_one

end AccelerationGradientNorm
