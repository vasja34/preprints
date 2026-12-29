module

public import CommonBounds.Mirror
public import CommonBounds.Glue

/-! # The comparison lemmas with continuity only on their stated intervals -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set Filter Topology

variable {B : Sheet} {l r x : ℝ} {d k w : ℝ → ℝ}

def holdEnds (l r : ℝ) (d : ℝ → ℝ) (x : ℝ) := d (max l (min x r))

theorem hold_cont (v : l ≤ r) (h : ContinuousOn d (Icc l r)) : Continuous (holdEnds l r d) :=
  h.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
    (fun _ => ⟨le_max_left _ _,max_le v (min_le_right _ _)⟩)

theorem hold_agrees (d : ℝ → ℝ) (i : l ≤ x) (j : x ≤ r) : holdEnds l r d x = d x := by
  rw [holdEnds,min_eq_left j,max_eq_right i]

theorem hold_slope {a : ℝ} (h : HasDerivAt d a x) (i : l < x) (j : x < r) :
    HasDerivAt (holdEnds l r d) a x := by
  apply h.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds i j] with u e
  exact hold_agrees _ e.1 e.2

theorem forward_interval (h : Rising B) (z : 0 ≤ B 0 0) (r1 : r ≤ 1)
    (f : ContinuousOn d (Icc 0 r)) (e : d 0 = 0)
    (p : ∀ ⦃t⦄, 0 < t → t < r → t < w t ∧ w t ≤ 1 ∧ t ≤ B t (w t) ∧ t ≤ B (w t) t ∧
      DifferentiableAt ℝ d t ∧ d t + (w t-t)*deriv d t/2 ≤ t)
    (i : 0 ≤ x) (j : x ≤ r) : d x ≤ B x x := by
  have v := i.trans j
  rw [← hold_agrees d i j]
  refine h.compare (k := fun t => deriv d t/2) le_rfl i (j.trans r1) (hold_cont v f) ?_ ?_
  · rwa [hold_agrees _ le_rfl v,e]
  intro t a b
  obtain ⟨c,k₁,m,n,g,u⟩ := p a (b.trans_le j)
  refine ⟨_,c,k₁,m,n,?_,?_⟩
  · rw [show 2*(deriv d t/2)=deriv d t by ring]
    exact hold_slope g.hasDerivAt a (b.trans_le j)
  · rw [hold_agrees d a.le (b.le.trans j)]
    linarith only [u]

theorem backward_interval (h : Shaped B) (l0 : 0 ≤ l) (r1 : r ≤ 1)
    (f : ContinuousOn d (Icc l r)) (e : d r ≤ B r r)
    (p : ∀ ⦃t⦄, l < t → t < r → DifferentiableAt ℝ d t ∧
      ∃ v, 0 ≤ v ∧ v < t ∧ B t v = v ∧ B v t = v ∧ d t - (t-v)*deriv d t/2 ≤ v)
    (i : l ≤ x) (j : x ≤ r) : d x ≤ B x x := by
  have v := i.trans j
  rw [← hold_agrees d i j]
  refine backward (k := fun t => deriv d t/2) h (l0.trans i) j r1 (hold_cont v f) ?_ ?_
  · rwa [hold_agrees _ v le_rfl]
  intro t a b
  obtain ⟨g,y,c,k₁,m,n,u⟩ := p (i.trans_lt a) b
  refine ⟨y,c,k₁,m.ge,n.ge,?_,?_⟩
  · rw [show 2*(deriv d t/2)=deriv d t by ring]
    exact hold_slope g.hasDerivAt (i.trans_lt a) b
  · rw [hold_agrees d (i.trans a.le) b.le]
    linarith only [u]

theorem Surface.capped {F : Sheet} (h : Surface r F) : Surface r (clipMargins F) where
  pos := fun _ _ i j k m => le_min (le_min i k) (h.pos i j k m)
  mono_x := fun _ _ _ i j k m n => min_le_min (min_le_min j le_rfl) (h.mono_x i j k m n)
  mono_y := fun _ _ _ i j k m n => min_le_min (min_le_min le_rfl j) (h.mono_y i j k m n)
  bend := h.bend.clip
  rect := h.clip_rect

theorem Surface.transfer {F G : Sheet} (h : Surface r F)
    (v : ∀ ⦃x y⦄, 0 ≤ x → x ≤ r → 0 ≤ y → y ≤ r → G x y = F x y) : Surface r G where
  pos := by
    intro x y i j l m
    rw [v i j l m]
    exact h.pos i j l m
  mono_x := by
    intro x y t i j l m n
    rw [v i (j.trans l) m n,v (i.trans j) l m n]
    exact h.mono_x i j l m n
  mono_y := by
    intro x y t i j l m n
    rw [v m n i (j.trans l),v m n (i.trans j) l]
    exact h.mono_y i j l m n
  bend := ⟨fun _ m n => (h.bend.1 m n).transfer le_rfl le_rfl (fun _ i j => v i j m n),
    fun _ i j => (h.bend.2 i j).transfer le_rfl le_rfl (fun _ m n => v i j m n)⟩
  rect := by
    intro x y a b i j l m n u
    unfold Mass
    rw [v i (j.trans l) (m.trans n) u,v (i.trans j) l m (n.trans u),
      v i (j.trans l) m (n.trans u),v (i.trans j) l (m.trans n) u]
    exact h.rect i j l m n u

theorem fan_interval (h : 0 ≤ r) (d0 : d 0 = 0) (c : ContinuousOn d (Icc 0 r))
    (u : ContinuousOn k (Icc 0 r)) (m : MonotoneOn k (Icc 0 r))
    (n : ∀ ⦃x⦄, x ∈ Icc 0 r → 0 ≤ k x)
    (a : ∀ ⦃x⦄, x ∈ Ioo 0 r → HasDerivAt d (2*k x) x)
    (b : ∀ ⦃x⦄, x ∈ Ioo 0 r → DifferentiableAt ℝ k x)
    (v : AntitoneOn (deriv k) (Ioo 0 r)) : Surface r (affineSheet d k) := by
  have z : Profile r (holdEnds 0 r d) (holdEnds 0 r k) (deriv k) := by
    refine ⟨?_,?_,⟨hold_cont h c,?_⟩,⟨hold_cont h u,?_⟩,?_,?_⟩
    · rw [hold_agrees _ le_rfl h,d0]
    · rw [hold_agrees _ le_rfl h]
      exact n ⟨le_rfl,h⟩
    · intro y i j
      simp only [hold_agrees k i.le j.le]
      exact hold_slope (a ⟨i,j⟩) i j
    · intro y i j
      exact hold_slope (b ⟨i,j⟩).hasDerivAt i j
    · intro y i j
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds i j)]
      exact m.derivWithin_nonneg
    · intro y t i j l
      exact v ⟨i,j.trans_lt l⟩ ⟨i.trans_le j,l⟩ j
  apply z.surface.transfer
  intro x y i j l g
  unfold affineSheet
  rw [hold_agrees _ i j,hold_agrees _ i j,hold_agrees _ l g,hold_agrees _ l g]

end CommonBounds
