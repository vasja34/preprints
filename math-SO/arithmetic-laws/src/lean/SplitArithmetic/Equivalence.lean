import SplitArithmetic.Changes

/-! Exact recovery up to conjugation, with and without the mark. -/
namespace SplitArithmetic
variable {T U A B : Op} {m : ℤ}

theorem conjugate_form (g : Change m A B) (T : Op) :
    compose A T = compose (compose (compose A T) B) A := by
  rw [comp_three _ B A, g.before, (comp_one _).1]

theorem positive_orientation {x y : ℤ} (e : |x| = |y|) :
    ∃ s : ℤ, s^2 = 1 ∧ y = s*x := by
  rcases (abs_eq_abs.mp e) with g | g
  · exact ⟨1, by decide, by rw [one_mul,g]⟩
  exact ⟨-1, by decide, by rw [g]; ring⟩

theorem tag_change (h : sameTag m T U) :
    ∃ A B, Change m A B ∧ act A (act T up) = act U up := by
  obtain ⟨p,a⟩ := h
  obtain ⟨s, hs, e⟩ := positive_orientation p
  obtain ⟨y,g⟩ := a
  refine ⟨_,_, matrix_shear hs (dvd_mul_right m y), ?_⟩
  rw [act_up, act_up]
  ext <;> simp [act, shear, e]
  linear_combination -g

theorem tag_sufficient (b : T.b ≠ 0) (h : sameTag m T U)
    (p : readings T = readings U) : conjugate m T U := by
  obtain ⟨A,B,g,k⟩ := tag_change h
  let V := compose (compose A T) B
  have e : compose A T = compose V A := conjugate_form g T
  have r : readings U = readings V := p.symm.trans (related_readings g e)
  obtain ⟨t,n⟩ := (same_readings U V).mp r
  have l : act U up = act V up := by rw [← k, ← act_compose, e, act_compose, g.fixes]
  rw [act_up, act_up] at l
  have z : U.b ≠ 0 := abs_pos.mp (h.1 ▸ abs_pos.mpr b)
  have uv := trace_norm_unique z (Prod.mk.inj l).1 (Prod.mk.inj l).2 t n
  exact ⟨A,B,g,by rw [uv,e]⟩

theorem shift_classification (s : T.b ≠ 0) (t : U.b ≠ 0) :
    sameReplies m T U ↔ conjugate m T U :=
  ⟨fun h => tag_sufficient s (tag_of_replies s t h) h.1, invariant⟩

theorem compressed_classification (s : T.b ≠ 0) (t : U.b ≠ 0) :
    conjugate m T U ↔ readings T = readings U ∧ sameTag m T U :=
  ⟨fun h => ⟨(invariant h).1, tag_of_replies s t (invariant h)⟩,
    fun h => tag_sufficient s h.2 h.1⟩

theorem conjugate_allowed (p : conjugate m T U) (h : permitted m T) : permitted m U := by
  obtain ⟨A,B,g,e⟩ := p
  have j := compose_closed (compose_closed g.forward h) g.backward
  rwa [e,comp_three,g.after,(comp_one _).1] at j

theorem ordinary_classification (s : T.b ≠ 0) (t : U.b ≠ 0) :
    (readings T = readings U ∧ ∀ r k : ℤ, 0 < k → (ordinary T r k ↔ ordinary U r k)) ↔
      ∃ A B, act A up = up ∧ compose A B = scalar 1 ∧ compose B A = scalar 1 ∧
        compose A T = compose U A := by
  simp only [← ordinary_case]
  rw [← sameReplies, shift_classification s t]
  constructor
  · rintro ⟨A,B,h,e⟩
    exact ⟨A,B,h.fixes,h.after,h.before,e⟩
  rintro ⟨A,B,x,y,z,e⟩
  exact ⟨A,B,⟨one_dvd _,one_dvd _,x,y,z⟩,e⟩

theorem strict_classification {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : ArrayZ ι} {q : Label ι} (s : Sheet P) (c : Frame P q m)
    (t : 0 < delta T) (u : 0 < delta U) :
    sameReplies m T U ↔ ∃ A B,
      Strict P q (act A) ∧ Strict P q (act B) ∧ act A up = up ∧
      compose A B = scalar 1 ∧ compose B A = scalar 1 ∧ compose A T = compose U A := by
  simp only [action_test s c, shift_classification (nonzero_corners t).1 (nonzero_corners u).1]
  constructor
  · rintro ⟨A,B,h,e⟩
    exact ⟨A,B,h.forward,h.backward,h.fixes,h.after,h.before,e⟩
  rintro ⟨A,B,v,w,x,y,z,e⟩
  exact ⟨A,B,⟨v,w,x,y,z⟩,e⟩

end SplitArithmetic
