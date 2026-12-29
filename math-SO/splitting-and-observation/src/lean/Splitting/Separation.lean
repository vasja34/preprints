import Splitting.Settings

/-! A distinguishing two-answer detector for a deficient family of settings. -/
namespace Splitting
open Term
variable {s : Term → Prop} {u x y d : Term}

def Inside (s : Term → Prop) (u x : Term) : Prop :=
  ∃ t, Span s u t ∧ x ≃ₛ u ◇ (t ◇ t)

theorem inside_congr (h : x ≃ₛ y) : Inside s u x → Inside s u y :=
  fun ⟨t,ht,e⟩ => ⟨t,ht,h.symm.trans e⟩

theorem inside_anchor (s : Term → Prop) (u : Term) : Inside s u u :=
  ⟨c, .base, (neutral _).symm.trans (.pair (.refl _) cc.symm)⟩

theorem inside_reverse (h : Inside s u (x ◇ u)) : Inside s u (mirror x ◇ u) := by
  obtain ⟨t,ht,e⟩ := h
  have k : x ≃ₛ t ◇ t := cancel (e.trans (.swap _ _))
  exact ⟨mirror t, .reverse ht, (Eqv.pair (mirror_congr k) (.refl _)).trans (.swap _ _)⟩

theorem inside_step (hd : Span s u d) (h : Inside s u x) : Inside s u (x ◇ (d ◇ d)) := by
  obtain ⟨t,ht,e⟩ := h
  exact ⟨t ◇ d,.combine ht hd,(Eqv.pair e (.refl _)).trans
    ((Eqv.assoc _ _ _).trans (.pair (.refl _) (shuffle t t d d)))⟩

theorem inside_slide (hd : Span s u d) (h : Inside s u (d ◇ x)) :
    Inside s u (mirror d ◇ x) := by
  have m : d ◇ (mirror d ◇ mirror d) ≃ₛ mirror d :=
    (Eqv.assoc _ _ _).symm.trans ((Eqv.pair (opposite _) (.refl _)).trans (first_neutral _))
  exact inside_congr ((Eqv.pair (.swap d x) (.refl _)).trans
    ((Eqv.assoc _ _ _).trans ((Eqv.pair (.refl x) m).trans (.swap _ _))))
    (inside_step (.reverse hd) h)

def Marks (s : Term → Prop) (u : Term) (q : Term → Bool) : Prop :=
  ∀ z, q z = true ↔ Inside s u z

variable {q : Term → Bool}

theorem indicator_object (mark : Marks s u q) : Respects q := by
  intro x y h
  rw [Bool.eq_iff_iff,mark,mark]
  exact ⟨inside_congr h,inside_congr h.symm⟩

theorem indicator_on (mark : Marks s u q) : Like q u := by
  rw [reflection]
  intro x
  rw [Bool.eq_iff_iff,mark,mark]
  refine ⟨inside_reverse, fun h => ?_⟩
  simpa only [reverse_twice] using inside_reverse h

theorem chosen (mark : Marks s u q) (v : Term) (hv : s v) : Like q v := by
  have h := indicator_object mark
  apply (like_equiv h (difference v u)).mp
  apply (good_shift h (indicator_on mark) _).mpr
  funext x
  rw [record,record,Bool.eq_iff_iff,mark,mark]
  have hd : Span s u (v ◇ mirror u) := .diff v hv
  refine ⟨inside_slide hd,fun e => ?_⟩
  simpa only [reverse_twice] using inside_slide (.reverse hd) e

theorem at_next (mark : Marks s u q) :
    q (a ◇ (u ◇ a)) = true ↔ Span s u a := by
  rw [mark]
  have k : a ◇ (u ◇ a) ≃ₛ u ◇ (a ◇ a) :=
    (Eqv.assoc _ _ _).symm.trans ((Eqv.pair (.swap _ _) (.refl _)).trans (.assoc _ _ _))
  constructor
  · rintro ⟨t,ht,e⟩
    have ee : a ◇ a ≃ₛ t ◇ t := cancel ((Eqv.swap _ u).trans
      (k.symm.trans (e.trans (.swap _ _))))
    exact .transport ht ((double_cancel _ _).mp ee).symm
  · exact fun h => ⟨a,h,k⟩

theorem differs (mark : Marks s u q) (cut : ¬Span s u a) :
    q (law a a a ◇ (u ◇ a)) = false ∧
    q (law b a a ◇ (u ◇ a)) = true := by
  have eq : b ◇ (u ◇ a) ≃ₛ u :=
    (Eqv.pair (.refl _) (.swap _ _)).trans ((Eqv.assoc _ _ _).symm.trans
      ((Eqv.pair ((Eqv.swap _ _).trans Eqv.splitC.symm) (.refl _)).trans (first_neutral _)))
  exact ⟨Bool.eq_false_iff.mpr (fun e => cut ((at_next mark).mp e)),
    (indicator_object mark _ _ eq).trans ((mark _).mpr (inside_anchor _ _))⟩

theorem selection (mark : Marks s u q) (hu : s u) : Tells s ↔ Span s u a := by
  refine ⟨fun h => ?_, fun gen _ hq hs => sufficient hq hu gen hs⟩
  have hq := indicator_object mark
  have e := h _ hq (chosen mark) a a (u ◇ a)
  have left : b ◇ (u ◇ a) ≃ₛ u :=
    (Eqv.swap _ _).trans (undo_common u a)
  exact (at_next mark).mp (e.trans
    ((hq _ _ left).trans ((mark _).mpr (inside_anchor _ _))))

end Splitting
