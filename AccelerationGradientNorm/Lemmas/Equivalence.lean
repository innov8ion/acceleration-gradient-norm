module

public import AccelerationGradientNorm.Lemmas.Identify
public import AccelerationGradientNorm.Lemmas.Embedding

public section
noncomputable section
open Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace AccelerationGradientNorm.OG

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem updates_unique (m : ℕ) (L : ℝ) (g : E → E) (x y u v : ℕ → E)
    (h : Updates m L g x y) (h' : Updates m L g u v) (e : x 0 = u 0)
    (n : ℕ) (hn : n ≤ m+1) : x n = u n ∧ y n = v n := by
  induction n with
  | zero => exact ⟨e,h.1.trans (e.trans h'.1.symm)⟩
  | succ i ih =>
    obtain ⟨ex,ey⟩ := ih (by omega)
    obtain ⟨hy,hx⟩ := h.2 i (by omega)
    obtain ⟨hv,hu⟩ := h'.2 i (by omega)
    have he : y (i+1) = v (i+1) := by rw [hy,hv,ex]
    exact ⟨by rw [hx,hu,ex,ey,he],he⟩

theorem table_iff_updates (m : ℕ) (L : ℝ) (g : E → E) (x : ℕ → E) :
    (∀ k ≤ m+1, x k = x 0 - (1/L) • ∑ i ∈ Finset.range k,
      table (m+1) i k • g (x i)) ↔ ∃ y, Updates m L g x y := by
  constructor
  · exact efficient m L x (fun i => g (x i))
  rintro ⟨y,hy⟩
  obtain ⟨u,h0,hu⟩ := trajectory_exists (table (m+1)) g (x 0) L
  obtain ⟨v,hv⟩ := efficient m L u (fun i => g (u i)) (by
    intro k _
    rw [h0]
    exact hu k)
  have he := updates_unique m L g x y u v hy hv h0.symm
  intro k hk
  rw [(he k hk).1,hu k]
  exact congrArg (fun z : E => x 0 - (1/L) • z) (Finset.sum_congr rfl (fun i hi => by
    rw [(he i ((Finset.mem_range.mp hi).le.trans hk)).1]))

theorem worst_case_iff [CompleteSpace E] (m : ℕ) (L : ℝ) (r : ℝ≥0∞) :
    realizes E (table (m+1)) L (m+1) r ↔
    ∃ (f : E → ℝ) (g : E → E) (z : E) (x y : ℕ → E),
      ConvexOn ℝ Set.univ f ∧ (∀ w, HasGradientAt f (g w) w) ∧
      (∀ w v, ‖g w - g v‖ ≤ L * ‖w-v‖) ∧ (∀ w, f z ≤ f w) ∧ f z < f (x 0) ∧
      Updates m L g x y ∧ r = ENNReal.ofReal (‖g (x (m+1))‖^2 / (L*(f (x 0)-f z))) := by
  constructor
  · rintro ⟨f,g,z,x,hc,hg,hl,hz,hgap,hx,hr⟩
    obtain ⟨y,hy⟩ := (table_iff_updates m L g x).mp hx
    exact ⟨f,g,z,x,y,hc,hg,hl,hz,hgap,hy,hr⟩
  rintro ⟨f,g,z,x,y,hc,hg,hl,hz,hgap,hy,hr⟩
  exact ⟨f,g,z,x,hc,hg,hl,hz,hgap,(table_iff_updates m L g x).mpr ⟨y,hy⟩,hr⟩

end AccelerationGradientNorm.OG
end
