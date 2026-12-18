module

public import AccelerationGradientNorm.Lemmas.Chain
public import AccelerationGradientNorm.Lemmas.Carry
public import AccelerationGradientNorm.Lemmas.Embedding

public section
noncomputable section
open Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace AccelerationGradientNorm.OG

namespace Carry
open Nat (fib)

@[expose] def chain := assemble rows

theorem window (j : ℕ) (hj : 0 < j) :
    55*fib (j+1) ≤ 89*fib j + 27 := by
  by_cases h : j < 10
  · interval_cases j <;> decide
  obtain ⟨k,rfl⟩ : ∃ k, j = k+10 := ⟨j-10, by omega⟩
  simp only [Nat.fib_add_two]
  omega

@[expose] def scale (j : ℕ) := seqT (fib j - 1)

theorem doubling (j : ℕ) (hj : 0 < j) : scale (j+1) ≤ 2 * scale j := by
  obtain _|k := j
  · omega
  have h : fib (k+1+1) ≤ 2*fib (k+1) := by
    rw [Nat.fib_add_two]
    have := Nat.fib_le_fib_succ (n := k)
    omega
  have hp : 0 < fib (k+1) := Nat.fib_pos.mpr (by omega)
  unfold scale
  rw [two_mul]
  exact (tmono (by omega : fib (k+1+1)-1 ≤ (fib (k+1)-1)+(fib (k+1)-1)+1)).trans
    (subadd _ _)

theorem cap (N j : ℕ) (hj : 0 < j) (hu : N < start (j+1)) :
    ((N:ℝ)+1)^2 ≤ 36*(2*scale j^2) := by
  have hwin : 55*(N+1) ≤ 233*fib j := by
    unfold start at hu
    rw [Nat.fib_add_two (n := j+1),Nat.fib_add_two (n := j)] at hu
    have := window j hj
    omega
  have h1 : 55*((N:ℝ)+1) ≤ 233 * (fib j:ℝ) := by exact_mod_cast hwin
  have ht : (fib j:ℝ)+1 ≤ 2*scale j := by
    have hl := t_lower (fib j - 1)
    rw [Nat.cast_sub (Nat.fib_pos.mpr hj),Nat.cast_one] at hl
    unfold scale
    linarith
  have he := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 55*((N:ℝ)+1))
    (show 55*((N:ℝ)+1) ≤ 466 * scale j by linarith) 2
  nlinarith [sq_nonneg (scale j)]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem accumulated (L : ℝ) (hL : 0 < L) (x g : ℕ → E) (f : ℕ → ℝ) (N : ℕ)
    (hp : ∀ i j, ‖g i-g j‖^2 / 2 ≤ L*(f i-f j-⟪g j,x i-x j⟫))
    (hx : ∀ n ≤ N, x n = x 0 - (1/L) • ∑ i ∈ Finset.range n, chain i n • g i)
    (j : ℕ) (hj : start j ≤ N) :
    (if j = 0 then 0 else 2*scale j^2 - 1/2) * ‖g (start j)‖^2 ≤
      L*(f 0 - f (start j)) := by
  induction j with
  | zero => simp [start]
  | succ j ih =>
    have hprev := ih ((inc (Nat.lt_succ_self j)).le.trans hj)
    let m := fib (j+1) - 1
    have he : m+1 = fib (j+1) := Nat.sub_add_cancel (Nat.fib_pos.mpr (by omega))
    have hr := local_run rows L x g N hx j hj
    rw [← he] at hr
    have h := energy m (fun k => x (start j+k)) (fun k => g (start j+k))
      (fun k => f (start j+k)) L hL (fun i k => hp _ _) hr
    rw [he,← next] at h
    simp only [Nat.add_zero] at h
    have hb : seqT m^2/2 - 1/2 ≤ (if j = 0 then 0 else 2*scale j^2 - 1/2) := by
      split
      · next hj =>
        subst j
        norm_num [m,seqT_zero]
      · next hj =>
        have he' : seqT m = scale (j+1) := rfl
        rw [he']
        have hp' : 0 ≤ scale (j+1) := by rw [← he']; linarith [(first_data m).2.2]
        nlinarith [pow_le_pow_left₀ hp' (doubling j (by omega)) 2]
    rw [ite_eq_right (Nat.succ_ne_zero j)]
    change (2*seqT m^2 - 1/2) * ‖g (start (j+1))‖^2 ≤ _
    linarith only [hprev,h,mul_le_mul_of_nonneg_right hb (sq_nonneg ‖g (start j)‖)]

private theorem selected_run [CompleteSpace E] (L : ℝ) (hL : 0 < L)
    (N j : ℕ) (hj : 0 < j) (hu : N < start (j+1)) {r : ℝ≥0∞}
    (hr : realizes E chain L (start j) r) :
    r ≤ ENNReal.ofReal (36 / ((N:ℝ)+1)^2) := by
  obtain ⟨f,g,z,x,hc,hg,hl,hz,h0,hx,rfl⟩ := hr
  have h := accumulated L hL x (fun i => g (x i)) (fun i => f (x i)) (start j)
    (fun i k => smooth_interpolation hL hc hg hl _ _) hx j le_rfl
  rw [ite_eq_right hj.ne'] at h
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_div_iff₀ (mul_pos hL (sub_pos.mpr h0)) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (cap N j hj hu) (sq_nonneg ‖g (x (start j))‖),
    smooth_gap hL hg hl hz (x (start j)),h]

@[expose] def selector (N : ℕ) := start (block N)

theorem selected36 (L : ℝ) (hL : 0 < L) :
    (∀ N, selector N ≤ N) ∧ ∀ N : ℕ, 0 < N →
    bestPerformance chain L N ≤ performance chain L false (selector N) ∧
    performance chain L false (selector N) ≤ ENNReal.ofReal (36 / ((N:ℝ)+1)^2) := by
  refine ⟨fun N => (loc N).1,fun N hn => ⟨best_le_selected _ _ _ _ (loc N).1, sSup_le ?_⟩⟩
  have hj : 0 < block N := by
    have hu := (loc N).2
    by_contra! h
    rw [show block N = 0 by omega,show start (0+1) = 1 by decide] at hu
    omega
  rintro r (hr | ⟨_,d,_,hr⟩) <;> exact selected_run L hL N _ hj (loc N).2 hr

end Carry

end AccelerationGradientNorm.OG
end
