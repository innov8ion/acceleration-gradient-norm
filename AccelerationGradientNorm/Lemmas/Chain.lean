module

public import AccelerationGradientNorm.Lemmas.Endpoint

public section
noncomputable section
open Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace AccelerationGradientNorm.OG

open Nat (fib)
@[expose] def start (j : ℕ) := fib (j+2) - 1
theorem next (j : ℕ) : start (j+1) = start j + fib (j+1) := by
  have h : 0 < fib (j+2) := Nat.fib_pos.mpr (by omega)
  unfold start
  rw [Nat.fib_add_two (n := j+1),show j+1+1 = j+2 by rfl]
  omega

theorem inc : StrictMono start := strictMono_nat_of_lt_succ fun j => by
  rw [next]
  exact Nat.lt_add_of_pos_right (Nat.fib_pos.mpr (by omega))

theorem cover (n : ℕ) : ∃ j, start j ≤ n ∧ n < start (j+1) := by
  induction n with
  | zero => exact ⟨0,by simp [start],by simpa [show start 0 = 0 by simp [start]] using inc (Nat.zero_lt_one)⟩
  | succ n ih =>
    obtain ⟨j,h,h'⟩ := ih
    by_cases hi : n+1 < start (j+1)
    · exact ⟨j,by omega,hi⟩
    exact ⟨j+1,by omega,lt_of_eq_of_lt (by omega : n+1 = start (j+1)) (inc (Nat.lt_succ_self (j+1)))⟩

@[expose] def block (i : ℕ) := (cover i).choose
theorem loc (i : ℕ) : start (block i) ≤ i ∧ i < start (block i + 1) :=
  (cover i).choose_spec

@[expose] def assemble (A : ℕ → ℕ → ℕ → ℝ) (i n : ℕ) : ℝ :=
  let k := block i
  A (fib (k+1)) (i-start k) (min (n-start k) (fib (k+1)))

theorem local_run (A : ℕ → ℕ → ℕ → ℝ) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (x g : ℕ → E) (N : ℕ)
    (hx : ∀ n ≤ N, x n = x 0 - (1/L) • ∑ i ∈ Finset.range n, assemble A i n • g i)
    (j : ℕ) (hj : start (j+1) ≤ N) (t : ℕ) (ht : t ≤ fib (j+1)) :
    x (start j + t) = x (start j + 0) - (1/L) • ∑ i ∈ Finset.range t,
      A (fib (j+1)) i t • g (start j+i) := by
  rw [next] at hj
  have prev (i : ℕ) (hi : i ∈ Finset.range (start j)) :
      assemble A i (start j + t) = assemble A i (start j) := by
    have hi' := Finset.mem_range.mp hi
    have hk : block i < j := inc.lt_iff_lt.mp ((loc i).1.trans_lt hi')
    have hle := inc.monotone (show block i + 1 ≤ j by omega)
    rw [next] at hle
    simp only [assemble, min_eq_right (show fib (block i+1) ≤ start j+t-start (block i) by omega),
      min_eq_right (show fib (block i+1) ≤ start j-start (block i) by omega)]
  have cur (i : ℕ) (hi : i ∈ Finset.range t) :
      assemble A (start j+i) (start j+t) = A (fib (j+1)) i t := by
    have hi' := Finset.mem_range.mp hi
    obtain ⟨hl,hu⟩ := loc (start j+i)
    have hk : block (start j+i) = j := by
      have h1 := inc.lt_iff_lt.mp (show start j < start (block (start j+i)+1) by omega)
      have h2 := inc.lt_iff_lt.mp (show start (block (start j+i)) < start (j+1) by rw [next]; omega)
      omega
    simp [assemble,hk,min_eq_left ht]
  rw [Nat.add_zero,hx _ (by omega : start j+t ≤ N),hx _ (by omega : start j ≤ N),
      Finset.sum_range_add,smul_add,← sub_sub]
  have e₁ := Finset.sum_congr (s₁ := Finset.range (start j)) rfl
    (fun i hi => congrArg (fun a : ℝ => a • g i) (prev i hi))
  have e₂ := Finset.sum_congr (s₁ := Finset.range t) rfl
    (fun i hi => congrArg (fun a : ℝ => a • g (start j+i)) (cur i hi))
  rw [e₁,e₂]

@[expose] def chain := assemble table

theorem fibBound (j : ℕ) (hj : 0 < j) : 8*fib (j+1) ≤ 13*fib j + 4 := by
  by_cases h : j < 6
  · interval_cases j <;> decide
  obtain ⟨k,rfl⟩ : ∃ k, j = k+6 := ⟨j-6, by omega⟩
  simp only [Nat.fib_add_two]
  omega

private lemma numerical (a b : ℝ) (ha : 1 ≤ a) (hb : a ≤ b) (h : 8*b ≤ 13*a+4) :
    4 * (a+2*b-1)^2 ≤ 45*a*b := by
  let y := b-1/2
  have hp := mul_nonneg (show 0 ≤ 13*a-8*y by unfold y; linarith)
    (show 0 ≤ 6*y-a by unfold y; linarith)
  have hp' := mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ y by unfold y; linarith)
  unfold y at hp hp'
  nlinarith

theorem budget (n j : ℕ) (hn : 0 < n) (_hl : start j ≤ n) (hu : n < start (j+1)) :
    4 * ((n:ℝ)+1)^2 ≤ 45*(fib j:ℝ)*(fib (j+1):ℝ) := by
  have hj : 0 < j := by
    by_contra! hf
    have : j = 0 := by omega
    subst j
    have : start (0+1) = 1 := by decide
    omega
  have h := numerical (fib j) (fib (j+1)) (by exact_mod_cast Nat.fib_pos.mpr hj)
    (by exact_mod_cast Nat.fib_le_fib_succ (n := j)) (by exact_mod_cast fibBound j hj)
  have hlt : (n:ℝ)+1+1 ≤ (fib j:ℝ) + 2 * (fib (j+1):ℝ) := by
    exact_mod_cast (show n+1+1 ≤ fib j + 2 * fib (j+1) by
      unfold start at hu
      rw [Nat.fib_add_two (n := j+1),Nat.fib_add_two (n := j)] at hu
      omega)
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith : (n:ℝ)+1 ≤ (fib j:ℝ)+2*(fib (j+1):ℝ)-1) 2) (by norm_num)) h

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem spent (L : ℝ) (hL : 0 < L) (x g : ℕ → E) (f : ℕ → ℝ) (N : ℕ)
    (hp : ∀ i j, ‖g i-g j‖^2 / 2 ≤ L*(f i-f j-⟪g j,x i-x j⟫))
    (hx : ∀ n ≤ N, x n = x 0 - (1/L) • ∑ i ∈ Finset.range n, chain i n • g i)
    (d : ℝ) (hd : ∀ i ≤ N, d ≤ ‖g i‖^2) (j : ℕ) (hj : start j ≤ N) :
    (fib j:ℝ) * fib (j+1) * d ≤ 4 * (L*(f 0 - f (start j))) := by
  induction j with
  | zero => simp [start]
  | succ j ih =>
    have hprev := ih ((inc (Nat.lt_succ_self j)).le.trans hj)
    let m := fib (j+1) - 1
    have he : m+1 = fib (j+1) := Nat.sub_add_cancel (Nat.fib_pos.mpr (by omega))
    have hr := local_run table L x g N hx j hj
    rw [← he] at hr
    have h := energy m (fun k => x (start j+k)) (fun k => g (start j+k))
      (fun k => f (start j+k)) L hL (fun i k => hp _ _) hr
    rw [he,← next] at h
    simp only [Nat.add_zero] at h
    have hcredit : (fib (j+1):ℝ)^2 ≤ 2 * (first m^2 - 1) := by
      rw [← he,Nat.cast_succ]
      nlinarith [credit m,Nat.cast_nonneg (α := ℝ) m]
    have hstep : (fib (j+1):ℝ)^2 * d ≤ 4 * (L*(f (start j)-f (start (j+1)))) := by
      refine (mul_le_mul_of_nonneg_left (hd _ hj) (sq_nonneg _)).trans ?_
      linarith only [h, mul_le_mul_of_nonneg_right hcredit (sq_nonneg ‖g (start (j+1))‖)]
    rw [Nat.fib_add_two (n := j),Nat.cast_add]
    linarith only [hprev,hstep]

private theorem best_run [CompleteSpace E] (L : ℝ) (hL : 0 < L) (N : ℕ) (hn : 0 < N)
    {r : ℝ≥0∞} (hr : realizesBest E chain L N r) :
    r ≤ ENNReal.ofReal (45 / ((N:ℝ)+1)^2) := by
  obtain ⟨f,g,z,x,hc,hg,hl,hz,h0,hx,rfl⟩ := hr
  obtain ⟨j,hj,hj'⟩ := cover N
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (Finset.range (N+1))
    (fun i => ‖g (x i)‖^2) Finset.nonempty_range_add_one
  have h := spent L hL x (fun i => g (x i)) (fun i => f (x i)) N
    (fun i k => smooth_interpolation hL hc hg hl _ _) hx (‖g (x i)‖^2)
    (fun k hk => hmin k (Finset.mem_range.mpr (by omega))) j hj
  refine (Finset.inf'_le _ hi).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_div_iff₀ (mul_pos hL (sub_pos.mpr h0)) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (budget N j hn hj hj') (sq_nonneg ‖g (x i)‖),
    mul_le_mul_of_nonneg_left (hz (x (start j))) hL.le, h]

theorem best45 (L : ℝ) (hL : 0 < L) (N : ℕ) (hn : 0 < N) :
    bestPerformance chain L N ≤ ENNReal.ofReal (45 / ((N:ℝ)+1)^2) := by
  apply sSup_le
  rintro r (hr | ⟨d,_,hr⟩) <;> exact best_run L hL N hn hr

end AccelerationGradientNorm.OG
end
