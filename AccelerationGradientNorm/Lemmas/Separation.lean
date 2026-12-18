module

public import AccelerationGradientNorm.Lemmas.Delay
public import AccelerationGradientNorm.Lemmas.Regular

public section
noncomputable section
open Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace AccelerationGradientNorm.OG

theorem separate (L : ℝ) (hL : 0 < L) (b : Bool) :
    (¬ ∀ β, Regular β → FiniteCap β L b) ∧
    (¬ ∀ β, FiniteCap β L b → Regular β) ∧
    (∃ β, ¬ Regular β ∧ limsup (scaled β L b) atTop = ENNReal.ofReal (1/2) ∧
      liminf (scaled β L b) atTop = ENNReal.ofReal (1/2)) ∧
    (∃ β, Regular β ∧ limsup (scaled β L b) atTop = ENNReal.ofReal 1 ∧
      ENNReal.ofReal (1 / root 1) < ENNReal.ofReal (1/2) ∧
      ENNReal.ofReal (1/2) ≤ liminf (scaled β L b) atTop) := by
  obtain ⟨hd,hirr⟩ := optimal_irregular L hL b
  have hn : ¬ Regular delayed := by
    rintro ⟨a,_,_,ha⟩
    exact hirr ⟨a,ha⟩
  obtain ⟨he,he',ht⟩ := regular_unbounded L hL b
  obtain ⟨hu,hu',hl,hr⟩ := regular_suboptimal L hL b
  refine ⟨fun h => ?_,fun h => hn (h delayed ?_),
    ⟨delayed,hn,hd,(optimal_convergence_bound _ _ hL b hd).liminf_eq⟩,
    ⟨unitGD,⟨1,zero_le_one,hu,hu'⟩,hl.limsup_eq,
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hr,
      regular_growth_bound unitGD L hL b 1 zero_le_one hu hu'⟩⟩
  · apply h edge _ ht.limsup_eq
    exact ⟨2,by norm_num,he,by simp only [he']; exact tendsto_const_nhds⟩
  · unfold FiniteCap
    rw [hd]
    exact ENNReal.ofReal_ne_top

end AccelerationGradientNorm.OG
end
