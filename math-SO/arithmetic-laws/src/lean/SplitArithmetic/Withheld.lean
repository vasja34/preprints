import SplitArithmetic.Unseen
import SplitArithmetic.Branches

/-! Test the heaviest remaining residue. At the last active one,
scan its list directly. Inactive residues also pass it, at the same list cost. -/
namespace SplitArithmetic.Cost
open Finset

variable {D : Data} {H B C : ℕ} {i : Index D} {A : Finset (Index D)} {T : Op} {P : Program}

theorem more (s : solves D.m T P B) (u : B ≤ C) : solves D.m T P C := by
  obtain ⟨L,b,r,e,v⟩ := s
  exact ⟨L,b,r,e,v.trans u⟩

theorem residual (h : i ∈ A) (g : 1 < A.card) (y : ∀ j ∈ A, toll H j ≤ toll H i) :
    1 + budget (A.erase i) H ≤ budget A H := by
  have m : 0 < budget A H := by
    have t : toll H i + min (heavy A H i).card (A.card-1) ≤ budget A H := (Finset.sup_le_iff.mp (le_refl (budget A H))) _ h
    have e := card_pos.mpr ⟨i,principal H h⟩
    omega
  suffices budget (A.erase i) H ≤ budget A H - 1 by omega
  apply Finset.sup_le_iff.mpr
  intro j u
  have z := (mem_erase.mp u).2
  have e : i ∈ heavy A H j := mem_filter.mpr ⟨h,y j z⟩
  have v : toll H j + min (heavy A H j).card (A.card-1) ≤ budget A H := (Finset.sup_le_iff.mp (le_refl (budget A H))) _ z
  have b := card_pos.mpr ⟨i,e⟩
  have p : heavy (A.erase i) H j = (heavy A H j).erase i := filter_erase _ _ _
  rw [p,card_erase_of_mem e,card_erase_of_mem h]
  omega

theorem plan (A : Finset (Index D)) (H : ℕ) : ∃ P, ∀ j : Index D,
    j ∈ A ∨ j ∉ active D H → ∀ T, promise (atRoot j) H T → solves D.m T P (budget A H) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases a : A.Nonempty
    case neg =>
      refine ⟨fun _ => .inl true,fun j h T u => ?_⟩
      have v := h.resolve_left (fun z => a ⟨j,z⟩)
      exact ⟨[],true,.output rfl,iff_of_true rfl (inactive u v),Nat.zero_le _⟩
    obtain ⟨i,h,y⟩ := exists_max_image A (toll H) a
    have e : toll H i + min (heavy A H i).card (A.card-1) ≤ budget A H := (Finset.sup_le_iff.mp (le_refl (budget A H))) _ h
    by_cases g : 1 < A.card
    case neg =>
      refine ⟨fixed (questions (atRoot i) H),fun j w T t => more ?_ (show toll H i ≤ _ by omega)⟩
      rcases w with w|w
      · obtain rfl := card_le_one.mp (by omega : A.card ≤ 1) _ w _ h
        exact ask_own t
      exact skip t w i
    obtain ⟨P,s⟩ := ih _ (erase_ssubset h)
    have b := residual h g y
    have l := card_pos.mpr ⟨i,principal H h⟩
    let q := Ask.test i.val 1 one_pos
    let f : ℤ → Program := fun x => if x=1 then fixed (questions (atRoot i) H) else P
    refine ⟨fork q f,fun j u T t => ?_⟩
    have k : reply D.m T q = 1 ↔ j=i := root_answer t.1
    by_cases r : j=i
    · subst j
      have d : solves D.m T (f (reply D.m T q)) (toll H i) := by
        rw [k.mpr rfl]
        exact ask_own t
      exact more (then_solve d) (by change 1 + _ ≤ _;omega)
    have d : solves D.m T (f (reply D.m T q)) (budget (A.erase i) H) := by
      have v := mt k.mp r
      simp only [f,v,↓reduceIte]
      exact s j (u.imp_left (fun x => mem_erase.mpr ⟨r,x⟩)) T t
    exact more (then_solve d) b

theorem hidden_optimum (D : Data) (h : 1 ≤ H) :
    IsLeast {B : ℕ | ∃ P, covers D H P B} (budget (active D H) H) := by
  obtain ⟨P,q⟩ := plan (active D H) H
  refine ⟨⟨P,fun i => charge (q i (em _))⟩,?_⟩
  rintro B ⟨p,e⟩
  exact hidden_lower h e

end SplitArithmetic.Cost
