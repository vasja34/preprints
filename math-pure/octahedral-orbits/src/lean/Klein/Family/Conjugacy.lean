import Klein.Family.Intertwine
import Klein.Family.Four

/-! Every subgroup abstractly isomorphic to S₄ is conjugate to the displayed one. -/
namespace Klein.Family
variable {p : ℕ} [Fact p.Prime] [Large p]
set_option maxHeartbeats 800000

theorem normalized_embedding (f : H p →* G p) (e₁ : f (label p 1) = el p 1)
    (e₂ : f (label p 2) = el p 2) (x : H p) : f x ∈ H p := by
  have eq (i : I) (a : Axis i) : f (label p i) = el p i := by
    rcases a with rfl|rfl|rfl
    · exact e₁
    · exact e₂
    have t : label p 1 * label p 2 = label p 3 :=
      Subtype.ext ((times_ok 1 2).trans (congrArg (el p) (by decide)))
    rw [← t,map_mul,e₁,e₂,times_ok,show times 1 2 = 3 by decide]
  obtain ⟨u,rfl⟩ := label_bij.2 x
  have a (i : I) (ai : Axis i) :
      ∃ j, Axis j ∧ MulAut.conj (f (label p u)) (el p i) = el p j := by
    have b := act_axis u i ai
    refine ⟨_,b,?_⟩
    rw [← eq i ai,← eq _ b,MulAut.conj_apply,← map_inv,← map_mul,← map_mul]
    exact congrArg f (Subtype.ext (act_ok u i))
  exact axes_normalizer _ (a _ (by decide)) (a _ (by decide))

theorem conjugacy (J : Subgroup (G p)) (e : J ≃* Equiv.Perm (Fin 4)) :
    ∃ t : G p, J.map (MulAut.conj t).toMonoidHom = H p := by
  let φ := (octahedral p).trans e.symm
  let f := J.subtype.comp φ.toMonoidHom
  have nj : Function.Injective f := fun _ _ h => φ.injective (Subtype.ext h)
  obtain ⟨t,h₁,h₂⟩ := align_embedding f nj
  refine ⟨t,Subgroup.eq_of_le_of_card_ge ?_ ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp hy
    obtain ⟨a,ha⟩ := φ.surjective ⟨x,hx⟩
    have m := normalized_embedding ((MulAut.conj t).toMonoidHom.comp f) h₁ h₂ a
    change MulAut.conj t (φ a).val ∈ H p at m
    rwa [ha] at m
  · rw [Subgroup.card_map_of_injective (MulAut.conj t).injective,Nat.card_congr φ.toEquiv]

theorem same_cosets (J : Subgroup (G p)) (e : J ≃* Equiv.Perm (Fin 4)) :
    ActionIso (G p) (G p ⧸ J) (G p) (X p) := by
  obtain ⟨t,eq⟩ := conjugacy J e
  apply (cosets_iso _ _).mpr
  refine ⟨MulAut.conj t,fun g => ?_⟩
  rw [← eq,Subgroup.mem_map]
  exact ⟨fun h => ⟨g,h,rfl⟩,fun ⟨x,h,hx⟩ => ((MulAut.conj t).injective hx) ▸ h⟩

variable [Mixed p]

theorem normalizer_s4 (J : Subgroup (G p)) (e : J ≃* Equiv.Perm (Fin 4)) :
    Subgroup.normalizer (J : Set (G p)) = J := by
  obtain ⟨t,eq⟩ := conjugacy J e
  let f := (MulAut.conj t).toMonoidHom
  have nj : Function.Injective f := (MulAut.conj t).injective
  have h := Subgroup.map_equiv_normalizer_eq J (MulAut.conj t)
  rw [eq,self_normalizing] at h
  exact (Subgroup.comap_map_eq_self_of_injective nj _).symm.trans (by
    rw [show f = (MulAut.conj t).toMonoidHom from rfl,h,← eq]
    exact Subgroup.comap_map_eq_self_of_injective nj J)

theorem family_bounds (J : Subgroup (G p)) (e : J ≃* Equiv.Perm (Fin 4)) :
    (ExactThree (G p) (G p ⧸ J) ↔ ¬SquareCase p) ∧
    (ExactFour (G p) (G p ⧸ J) ↔ SquareCase p) ∧
    (ExactThree (G p) (Conjugates J) ↔ ¬SquareCase p) ∧
    (ExactFour (G p) (Conjugates J) ↔ SquareCase p) := by
  have a := same_cosets J e
  have b := Conjugates.coset_equivalent (normalizer_s4 J e)
  have t := a.exact.trans criterion
  have u : ExactFour (G p) (G p ⧸ J) ↔ SquareCase p :=
    Iff.trans (and_congr ⟨a.rc 4,a.symm.rc 4⟩ (not_congr ⟨a.rc 3,a.symm.rc 3⟩)) criterion_four
  exact ⟨t,u,b.symm.exact.trans t,
    Iff.trans (and_congr ⟨b.symm.rc 4,b.rc 4⟩ (not_congr ⟨b.symm.rc 3,b.rc 3⟩)) u⟩

end Klein.Family

