module

public import CommonBounds.Rescaled

/-! # Pasting between two saturated intervals -/

@[expose] public section
noncomputable section
namespace CommonBounds

variable {x y z a b u h w s : ℝ} {q f : ℝ → ℝ}

theorem cap_chord (c : ∀ ⦃t⦄, UnitPt t → f t ≤ min t u)
    (i : 0 ≤ x) (l : x ≤ y) (e : y ≤ z) (k : z ≤ 1) (eq : f y = min y u) :
    Chord f x y z := by
  have ht := add_le_add
    (mul_le_mul_of_nonneg_left (c ⟨i,l.trans (e.trans k)⟩) (sub_nonneg.mpr e))
    (mul_le_mul_of_nonneg_left (c ⟨i.trans (l.trans e),k⟩) (sub_nonneg.mpr l))
  unfold Chord
  rw [eq]
  exact ht.trans (Chord.infimum (f:=fun t => t) (g:=fun _ => u)
    (by unfold Chord; linarith) (by unfold Chord; linarith) l e)

theorem paste_caps (c : ∀ ⦃t⦄, UnitPt t → f t ≤ min t u)
    (d : ∀ ⦃t⦄, UnitPt t → t ≤ a ∨ b ≤ t → f t = min t u)
    (m : ∀ ⦃x y z⦄, 0 ≤ x → x ≤ y → y ≤ z → z ≤ 1 → a ≤ x → z ≤ b → Chord f x y z) :
    Bends 0 1 f := by
  intro x y z i l e k
  by_cases eq : y ≤ a ∨ b ≤ y
  · exact cap_chord c i l e k (d ⟨i.trans l,e.trans k⟩ eq)
  push Not at eq
  have step : ∀ ⦃p⦄, 0 ≤ p → p ≤ y → a ≤ p → Chord f p y z := by
    intro p n r v
    rcases le_total z b with z1|z1
    · exact m n r e k v z1
    have ab := d ⟨(n.trans r).trans eq.2.le,z1.trans k⟩ (Or.inr le_rfl)
    exact ((m n r eq.2.le (z1.trans k) v le_rfl).chain
      (cap_chord c (n.trans r) eq.2.le z1 k ab) r eq.2 z1).1
  rcases le_total a x with t|t
  · exact step i l t
  have ax := d ⟨i.trans t,eq.1.le.trans (e.trans k)⟩ (Or.inl le_rfl)
  exact ((cap_chord c i t eq.1.le (e.trans k) ax).chain
    (step (i.trans t) eq.1.le le_rfl) t eq.1 e).2

def perturbation (q : ℝ → ℝ) (s h w : ℝ) (x y : ℝ) :=
  commonBound q x y+w*(scaledLaw s h x y-gammaSlope (s^2)*(x+y))

def joinedCap (q : ℝ → ℝ) (s h w : ℝ) (x y : ℝ) :=
  if s^2*y ≤ x ∧ s^2*x ≤ y then clipMargins (perturbation q s h w) x y else min x y

theorem InteriorRoot.perturbed (g : InteriorRoot s) (f : Slope q (s^2))
    (p : 0 < h) (v : 0 ≤ w) : Separate 0 1 (perturbation q s h w) := by
  have t := (convex_ceiling f.tent).1.bend
  have j := g.scaled_bends p
  constructor
  · intro u u0 u1 x y z i l e k
    have r := t.1 u0 u1 i l e k
    have o := j.1 u0 u1 i l e k
    simp only [Chord,perturbation] at r o ⊢
    linarith only [r,mul_le_mul_of_nonneg_left o v]
  intro u u0 u1 x y z i l e k
  have r := t.2 u0 u1 i l e k
  have o := j.2 u0 u1 i l e k
  simp only [Chord,perturbation] at r o ⊢
  linarith only [r,mul_le_mul_of_nonneg_left o v]

theorem joined_cap_le (q : ℝ → ℝ) (s h w x y : ℝ) : joinedCap q s h w x y ≤ min x y := by
  unfold joinedCap clipMargins
  split
  · exact min_le_left _ _
  exact le_rfl

theorem Tent.joined_sym (f : Tent q) (i : UnitPt x) (j : UnitPt y) :
    joinedCap q s h w x y = joinedCap q s h w y x := by
  unfold joinedCap clipMargins perturbation
  rw [min_comm x y,f.symmetry i j,scaled_sym s h x y,add_comm x y]
  simp only [and_comm]

theorem InteriorRoot.joined_least (g : InteriorRoot s) (f : Slope q (s^2))
    (p : 0 < h) (v : 0 ≤ w) (i : UnitPt x) (j : UnitPt y) :
    commonBound q x y ≤ joinedCap q s h w x y := by
  have ce := (convex_ceiling f.tent).1
  have m := le_min (ce.le_x i j) (ce.le_y i j)
  unfold joinedCap
  split
  · rename_i inside
    have c : gammaSlope (s^2)*(x+y) ≤ scaledLaw s h x y := by
      rcases le_total x y with l|l
      · exact g.scaled_inside p i.1 l inside.1
      rw [scaled_sym,add_comm x y]
      exact g.scaled_inside p j.1 l inside.2
    exact le_min m (le_add_of_nonneg_right (mul_nonneg v (sub_nonneg.mpr c)))
  exact m

theorem InteriorRoot.joined_shape (g : InteriorRoot s) (f : Slope q (s^2))
    (p : 0 < h) (v : 0 ≤ w) : Separate 0 1 (joinedCap q s h w) := by
  have sp := sq_pos_of_pos g.pos
  have row (u : ℝ) (j : UnitPt u) : Bends 0 1 (fun t => joinedCap q s h w t u) := by
    apply paste_caps (a:=s^2*u) (b:=u/s^2) (u:=u) (fun _ _ => joined_cap_le ..)
    · intro t i e
      refine le_antisymm (joined_cap_le ..) (le_trans ?_ (g.joined_least f p v i j))
      rcases e with a|a
      · rw [f.on_wedge i j a]
        exact min_le_left _ _
      rw [f.tent.symmetry i j,f.on_wedge j i ((div_le_iff₀' sp).mp a)]
      exact min_le_right _ _
    intro x y z i l e k d m
    have eq (t : ℝ) (r : x ≤ t) (s1 : t ≤ z) :
        joinedCap q s h w t u = clipMargins (perturbation q s h w) t u := by
      rw [joinedCap,ite_eq_left (And.intro (d.trans r) ((le_div_iff₀' sp).mp (s1.trans m)))]
    simp only [Chord]
    rw [eq _ le_rfl (l.trans e),eq _ (l.trans e) le_rfl,eq _ l e]
    exact (g.perturbed f p v).clip.1 j.1 j.2 i l e k
  refine ⟨fun _ i j => row _ ⟨i,j⟩,?_⟩
  intro u i j
  exact (row u ⟨i,j⟩).transfer le_rfl le_rfl fun _ a b => f.tent.joined_sym ⟨i,j⟩ ⟨a,b⟩

end CommonBounds
