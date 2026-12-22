module

public import CubicLifts.Digits

/-! The two recovered heights are independent parameters on the entire
coefficient fibre. The marks may come from one direction or two. -/

@[expose] public section
namespace CubicLifts
variable {p k : ℕ} [Fact p.Prime] {a : ZMod p × ZMod p}

structure Mark (k : ℕ) (a : ZMod p × ZMod p) where
  d : Level p k × Level p k
  P : ZMod p × ZMod p
  hp : 5 ≤ p
  hs : smooth a
  hd : primitive d
  ho : ordinary a (pairMap (reduce p k) d) P

namespace Mark
variable (U : Mark k a)

def base : ZMod p := phase (pairMap (reduce p k) U.d) U.P

theorem exists_unique (c : Lifts k a) :
    ∃! X, pairMap (reduce p k) X = U.P ∧ contact c.val U.d X :=
  critical_lift (level_map p k) (two_ne U.hp) (by rw [c.property]; exact U.hs)
    U.hd (by rw [c.property]; exact U.ho)

noncomputable def point (c : Lifts k a) := (U.exists_unique c).choose

theorem point_spec (c : Lifts k a) :
    pairMap (reduce p k) (U.point c) = U.P ∧ contact c.val U.d (U.point c) :=
  (U.exists_unique c).choose_spec.1

noncomputable def height (c : Lifts k a) : Above k U.base :=
  ⟨phase U.d (U.point c),by rw [map_phase,(U.point_spec c).1]; rfl⟩

theorem determined {c c' : Lifts k a} (he : harmonic c.val U.d = harmonic c'.val U.d) :
    U.height c = U.height c' :=
  Subtype.ext (same_height U.hp (by rw [c.property]; exact U.hs) U.hd
    (c'.property.trans c.property.symm) (by rw [c.property]; exact U.ho)
    (U.point_spec c) (U.point_spec c') he)

theorem linear_constraint {c c' : Lifts k a} (he : U.height c = U.height c') :
    ∃ r, reduce p k r = U.P.1 ∧ r * (c'.val.1-c.val.1) + (c'.val.2-c.val.2) = 0 :=
  contact_row (level_map p k) (two_ne U.hp) U.hd U.ho.2
    (U.point_spec c) (U.point_spec c') (congrArg Subtype.val he)

theorem independent (V : Mark k a) (hne : U.P.1 ≠ V.P.1) :
    Function.Bijective (fun c : Lifts k a => (U.height c,V.height c)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro c c' h
    exact Subtype.ext (two_rows (level_map p k) hne
      (U.linear_constraint (congrArg Prod.fst h)) (V.linear_constraint (congrArg Prod.snd h)))
  · rw [lifts_card,Fintype.card_prod,above_card,above_card,two_mul,← pow_add]

theorem unique_parity (c : Lifts k a) :
    ∃ b : ZMod 2, ∀ t : Above k U.base, (profile c.val U.d t.val : ZMod 2) =
      b + if U.height c = t then 1 else 0 := by
  obtain ⟨b,hb⟩ := profile_parity (level_map p k) (two_ne U.hp)
    (by rw [c.property]; exact U.hs) U.hd (by rw [c.property]; exact U.ho) (U.point_spec c)
  refine ⟨b,fun t => ?_⟩
  rw [hb _ t.property]
  simp only [height,Subtype.ext_iff]

end Mark

theorem select_marks (hp : 5 ≤ p) {d : Level p k × Level p k} (hs : smooth a)
    (hd : primitive d) (hm : twoMarks a (pairMap (reduce p k) d)) :
    ∃ U V : Mark k a, U.d = d ∧ V.d = d ∧ U.P.1 ≠ V.P.1 ∧ U.base ≠ V.base := by
  obtain ⟨P,Q,hP,hQ,hne⟩ := two_ordinary (two_ne hp) (three_ne hp) hs (prim_reduce _ hd) hm
  refine ⟨⟨d,P,hp,hs,hd,hP⟩,⟨d,Q,hp,hs,hd,hQ⟩,rfl,rfl,hne,?_⟩
  intro he
  exact hne (congrArg Prod.fst (unique_contact (prim_reduce _ hd) hP hQ.1 he))

end CubicLifts
