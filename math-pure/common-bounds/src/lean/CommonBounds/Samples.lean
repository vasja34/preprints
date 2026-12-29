module

public import CommonBounds.Ceiling
public import CommonBounds.Transfer

/-! # Starting with only k+1 diagonal observations -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set

def Readings (k : ℕ) (q d : ℝ → ℝ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ ⦃t⦄, Node k t →
    inputDiagonal q t ≤ d t + ε ∧ d t ≤ inputDiagonal q t + ε

def deficitScan (k : ℕ) (d : ℝ → ℝ) (x y : ℝ) :=
  sSup ((fun t => t-d t) '' {t | Node k t ∧ x ≤ t ∧ t ≤ y})
def nodeEntry (k : ℕ) (d : ℝ → ℝ) (x y : ℝ) :=
  min x (y - deficitScan k d x y)
def nodeTable (k : ℕ) (d : ℝ → ℝ) : Sheet :=
  fun x y => nodeEntry k d (min x y) (max x y)

variable {k : ℕ} {x y z ε a : ℝ} {q d : ℝ → ℝ} {C : Sheet}

theorem Tent.interval_top (h : Tent q) (i : UnitPt x) (j : UnitPt y) (l : x ≤ y) :
    a ≤ inputTop q x y ↔ a ≤ x ∧ ∀ ⦃t⦄, x ≤ t → t ≤ y → a ≤ y-q t := by
  constructor
  · intro b
    obtain ⟨F,f,e⟩ := h.exact_top i j l
    rw [← e] at b
    exact ⟨b.trans (f.1.le_x i j),fun _ m n => b.trans (diagonal_step f i j m n)⟩
  rintro ⟨b,c⟩
  apply le_min b
  obtain ⟨s,hs,xs,_,v,_⟩ := h.upper_max i
  obtain ⟨t,ht,ty,_,w,_⟩ := h.lower_max j
  rw [v,w]
  rcases le_total x t with e|e
  · exact (c e ty).trans (le_max_left _ _)
  rcases le_total s y with g|g
  · exact le_max_of_le_right (by linarith only [c xs g])
  by_contra! p
  have bnd := max_lt_iff.mp p
  have u := h.between ht hs e xs (p:=y-a) (by linarith [bnd.1]) (by linarith [bnd.2])
  linarith only [u,c le_rfl l]

theorem near_node (h : 0 < k) (i : Node k x) (j : Node k y) (s : x ≤ z) (t : z ≤ y) :
    ∃ w, Node k w ∧ x ≤ w ∧ w ≤ y ∧ z-w ≤ 1/(2*k) ∧ w-z ≤ 1/(2*k) := by
  have c := cell_at h ⟨i.1.1.trans s,t.trans j.1.2⟩
  have kp : 0 < (k:ℝ) := by positivity
  have u := c.outside h i
  have v := c.outside h j
  have m : rightNode k z-leftNode k z = 1/(2*k)+1/(2*k) := by
    field_simp
    linarith only [c.len]
  have b : 0 ≤ 1/(2*(k:ℝ)) := by positivity
  rcases le_total (z-leftNode k z) (rightNode k z-z) with l|l
  · refine ⟨_,c.left,?_,c.lo.trans t,by linarith only [l,m],by linarith only [b,c.lo]⟩
    rcases u with e|e
    · exact e
    linarith [c.lo]
  refine ⟨_,c.right,s.trans c.hi,?_,by linarith only [b,c.hi],by linarith only [l,m]⟩
  rcases v with e|e
  · linarith [c.hi]
  exact e

theorem scan_ge (h : 0 < k) (d : ℝ → ℝ) (i : Node k z) (s : x ≤ z) (t : z ≤ y) :
    z-d z ≤ deficitScan k d x y := by
  have v : Set.Finite {u | Node k u ∧ x ≤ u ∧ u ≤ y} :=
    (nodes_finite h).subset (fun _ m => m.1)
  exact le_csSup (v.image (fun u => u-d u)).bddAbove ⟨z,⟨i,s,t⟩,rfl⟩

theorem Readings.low (r : Readings k q d ε) (f : BelowDiag (inputDiagonal q) C)
    (i : Node k x) (j : Node k y) (l : x ≤ y) : C x y ≤ nodeEntry k d x y+ε := by
  have v : deficitScan k d x y ≤ y-C x y+ε := by
    refine csSup_le ⟨x-d x,x,⟨i,le_rfl,l⟩,rfl⟩ ?_
    rintro _ ⟨t,⟨a,b,c⟩,rfl⟩
    have g := (r.2 a).1
    unfold inputDiagonal at g
    linarith only [g,diagonal_step f i.1 j.1 b c]
  apply sub_le_iff_le_add.mp
  exact le_min (by linarith only [r.1,f.1.le_x i.1 j.1]) (by linarith only [v])

theorem Readings.high (r : Readings k q d ε) (h : Tent q) (p : 0 < k)
    (i : Node k x) (j : Node k y) (l : x ≤ y) :
    nodeEntry k d x y ≤ inputTop q x y+(ε+1/(2*k)) := by
  apply sub_le_iff_le_add.mp
  apply (h.interval_top i.1 j.1 l).mpr
  refine ⟨(sub_le_self _ (add_nonneg r.1 (by positivity))).trans (min_le_left _ _),?_⟩
  intro t a b
  obtain ⟨w,g,m,n,u,v⟩ := near_node p i j a b
  have z : q t-q w ≤ 1/(2*k) := by
    rcases le_total t w with e|e
    · exact (h.bounds (i.1.1.trans a) e g.1.2).2.trans v
    exact (h.bounds g.1.1 e (b.trans j.1.2)).1.trans u
  have s := (r.2 g).2
  unfold inputDiagonal at s
  unfold nodeEntry
  linarith only [min_le_right x (y-deficitScan k d x y),s,z,scan_ge p d g m n]

theorem Readings.grid_input (r : Readings k q d ε) (f : BelowDiag (inputDiagonal q) C) :
    GridUnder k C (addOffset (nodeTable k d) ε) := by
  intro s t i j
  unfold addOffset nodeTable
  rcases le_total s t with e|e
  · rw [min_eq_left e,max_eq_right e]
    exact r.low f i j e
  rw [min_eq_right e,max_eq_left e]
  exact r.low f.flip j i e

theorem Readings.grid_output (r : Readings k q d ε) (h : Tent q) (p : 0 < k) :
    GridUnder k (nodeTable k d) (addOffset (commonBound q) (ε+1/(2*k))) := by
  intro s t i j
  have c := (convex_ceiling h).2.1
  unfold addOffset nodeTable
  rcases le_total s t with e|e
  · rw [min_eq_left e,max_eq_right e]
    obtain ⟨F,f,v⟩ := h.exact_top i.1 j.1 e
    exact (r.high h p i j e).trans (add_le_add_left (v.ge.trans (c f i.1 j.1)) _)
  rw [min_eq_right e,max_eq_left e]
  obtain ⟨F,f,v⟩ := h.exact_top j.1 i.1 e
  exact (r.high h p j i e).trans (add_le_add_left (v.ge.trans (c f.flip i.1 j.1)) _)

end CommonBounds
