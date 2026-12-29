module

public import CommonBounds.Rounds
public import Mathlib.Data.Set.Finite.Lattice

/-! # An exactly evaluable row operation on arbitrary arrays -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set

def options (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :=
  insert (f x) {v : ℝ | ∃ l r, Node k l ∧ Node k r ∧ l < x ∧ x < r ∧
    v = ((r-x)*f l+(x-l)*f r)/(r-l)}

def bestChord (k : ℕ) (f : ℝ → ℝ) (x : ℝ) := sSup (options k f x)
def rowSweep (k : ℕ) (F : Sheet) : Sheet := fun x y => bestChord k (fun t => F t y) x
def rounds (k : ℕ) (F : Sheet) : ℕ → Sheet
  | 0 => F
  | n+1 => transposeSheet (rowSweep k (transposeSheet (rowSweep k (rounds k F n))))

variable {k : ℕ} {x y z b p : ℝ} {f g : ℝ → ℝ} {F G : Sheet}

theorem nodes_finite (h : 0 < k) : Set.Finite {x | Node k x} := by
  apply ((finite_Iic k).image (fun i : ℕ => (i:ℝ)/k)).subset
  rintro t ⟨u,i,e⟩
  have a : (i:ℝ) ≤ k := by rw [← e]; nlinarith [u.2,Nat.cast_nonneg (α:=ℝ) k]
  exact ⟨i,Nat.cast_le.mp a,(div_eq_iff (by positivity : (k:ℝ) ≠ 0)).mpr e.symm⟩

theorem options_finite (h : 0 < k) (f : ℝ → ℝ) (x : ℝ) : Set.Finite (options k f x) := by
  refine Set.Finite.insert _ ?_
  apply (((nodes_finite h).prod (nodes_finite h)).image
    (fun w => ((w.2-x)*f w.1+(x-w.1)*f w.2)/(w.2-w.1))).subset
  rintro t ⟨l,r,i,j,_,_,e⟩
  exact ⟨(l,r),⟨i,j⟩,e.symm⟩

theorem row_above (h : 0 < k) (f : ℝ → ℝ) (x : ℝ) : f x ≤ bestChord k f x :=
  le_csSup (options_finite h f x).bddAbove (mem_insert _ _)

theorem row_under (f : ℝ → ℝ) (i : Node k x)
    (cover : ∀ ⦃t⦄, Node k t → f t ≤ g t) (q : GridBend k g) :
    bestChord k f x ≤ g x := by
  refine csSup_le ⟨f x,mem_insert _ _⟩ ?_
  intro t v
  rcases v with e|⟨l,r,j,u,a,d,w⟩
  · exact e.trans_le (cover i)
  rw [w]
  apply (div_le_iff₀ (sub_pos.mpr (a.trans d))).mpr
  have m := q j i u a d
  unfold Chord at m
  linarith only [m,mul_le_mul_of_nonneg_left (cover j) (sub_nonneg.mpr d.le),
    mul_le_mul_of_nonneg_left (cover u) (sub_nonneg.mpr a.le)]

theorem row_concave (h : 0 < k) (f : ℝ → ℝ) : GridBend k (bestChord k f) := by
  intro s t u i j q l r
  let a := bestChord k f t
  let R := {v | ∃ z, Node k z ∧ t < z ∧ v = (f z-a)/(z-t)}
  let L := {v | ∃ z, Node k z ∧ z < t ∧ v = (a-f z)/(t-z)}
  have ord : ∀ d ∈ R, ∀ e ∈ L, d ≤ e := by
    rintro d ⟨z,g,m,rfl⟩ e ⟨x,b,w,rfl⟩
    have bnd : ((z-t)*f x+(t-x)*f z)/(z-x) ≤ a :=
      le_csSup (options_finite h f t).bddAbove (Or.inr ⟨x,z,b,g,w,m,rfl⟩)
    apply (div_le_div_iff₀ (sub_pos.mpr m) (sub_pos.mpr w)).mpr
    linarith only [(div_le_iff₀ (sub_pos.mpr (w.trans m))).mp bnd]
  obtain ⟨p,v,w⟩ := between_sets (A:=R) (B:=L) ⟨_,u,q,r,rfl⟩ ⟨_,s,i,l,rfl⟩ ord
  have d : ∀ ⦃x⦄, Node k x → f x ≤ a+(x-t)*p := by
    intro x b
    rcases lt_trichotomy t x with e|e|e
    · linarith only [(div_le_iff₀ (sub_pos.mpr e)).mp (v _ ⟨x,b,e,rfl⟩)]
    · rw [← e,sub_self,zero_mul,add_zero]
      exact row_above h f t
    linarith only [(le_div_iff₀ (sub_pos.mpr e)).mp (w _ ⟨x,b,e,rfl⟩)]
  have g : GridBend k (fun z => a+(z-t)*p) := by
    intro m n o _ _ _ _ _
    unfold Chord
    exact le_of_eq (by ring)
  change (u-t)*bestChord k f s+(t-s)*bestChord k f u ≤ (u-s)*a
  linarith only [mul_le_mul_of_nonneg_left (row_under f i d g) (sub_nonneg.mpr r.le),
    mul_le_mul_of_nonneg_left (row_under f q d g) (sub_nonneg.mpr l.le)]

theorem sweep_top (h : 0 < k) (F : Sheet) : GridUnder k F (rowSweep k F) :=
  fun x y _ _ => row_above h (fun t => F t y) x

theorem sweep_rows (h : 0 < k) (F : Sheet) : GridRows k (rowSweep k F) :=
  fun _ _ => row_concave h _

theorem sweep_under (q : GridUnder k F G) (r : GridRows k G) :
    GridUnder k (rowSweep k F) G :=
  fun _ _ i j => row_under _ i (fun _ t => q t j) (r j)

end CommonBounds
