import Splitting.WitnessProfiles
namespace Splitting.Actions.Witness
open ActionLaw Cutoffs

variable {p : Int} {a : Bool → Int} {h : Nat}

/-- These counts refer to actual existential sentences on integer actions. -/
def Spectrum (p : Int) (a : Bool → Int) (h : Nat) : Prop :=
  ∃ U V : List Profile, U.Nodup ∧ V.Nodup ∧
    U.length = 3*h-1 ∧ V.length = h^2+1 ∧
    (∀ P, P ∈ U ↔ Exact 1 p a h P) ∧
    (∀ P, P ∈ V ↔ Exact 2 p a h P) ∧
    (∀ P, P ∈ V ↔ AnyArity p a h P)

theorem arithmetic_transfer (pr : PrimeBlock p) (da : Directions p a) (hh : 0 < h) :
    (∀ P, Exact 1 p a h P ↔ P ∈ (singleLabels h).map cut) ∧
    (∀ P, Exact 2 p a h P ↔ P ∈ (allLabels h).map cut) ∧
    (∀ P, AnyArity p a h P ↔ P ∈ (allLabels h).map cut) := by
  refine transfer hh _ _ _ (fun _ e => ⟨1,e⟩) (fun _ e => ⟨2,e⟩) ?_ ?_
    (realize_menu pr da h) (product p a h)
  · rintro _ ⟨n,q,rfl⟩
    exact down p a h q
  · rintro _ ⟨q,rfl⟩
    exact cover pr da.unit h q

theorem spectrum (pr : PrimeBlock p) (da : Directions p a) (hh : 0 < h) :
    Spectrum p a h := by
  obtain ⟨one,two,many⟩ := arithmetic_transfer pr da hh
  exact ⟨_,_,(single_count hh).1,(all_count h).1,(single_count hh).2.1,
    (all_count h).2.1,fun P => (one P).symm,fun P => (two P).symm,fun P => (many P).symm⟩

theorem all_heights_at_three (h : Nat) (hh : 0 < h) :
    Spectrum 3 branch h := spectrum three directions3 hh

theorem ordinary_record_and_spectrum (h : Nat) (hh : 0 < h) :
    Spectrum 3 branch h ∧
    (∀ s t i j, 0 < i → i ≤ h → 0 < j → j ≤ h →
      Record.SameRecord (branch s) i (branch t) j) ∧
    (∀ (s : Bool) (b : Nat) (n : Nat) (q : Body n),
      Holds 3 (branch s) b q ↔ Realizes (branch s) b q) :=
  ⟨all_heights_at_three h hh,
    fun s t _ _ hi _ hj _ => Record.same_record (directions3.unit s) hi (directions3.unit t) hj,
    fun _ _ _ _ => Iff.rfl⟩

/-- Outside a single block two closed unary tests can use the same printed name.
    Their truth values can then be conjoined. This realizes every many-witness profile. -/
theorem two_closed_tests (pr : PrimeBlock p) (da : Directions p a)
    (P : Profile) : AnyArity p a h P ↔
    ∃ q r : Body 1, P = meet (prof p a h q) (prof p a h r) := by
  constructor
  · rintro ⟨n,x,rfl⟩
    obtain ⟨U,V,u,v,_,e⟩ := (two_tests _ _).mp (down p a h x)
    obtain ⟨q,hu⟩ := realize_menu pr da h U ((menu_iff ..).mpr u)
    obtain ⟨r,hv⟩ := realize_menu pr da h V ((menu_iff ..).mpr v)
    exact ⟨q,r,by rw [← hu,← hv];exact e⟩
  · rintro ⟨q,r,rfl⟩
    exact ⟨2,product p a h _ _ ⟨q,rfl⟩ ⟨r,rfl⟩⟩

theorem block_boundary (pr : PrimeBlock p) (da : Directions p a) (hh : 0 < h) :
    (∃ P, AnyArity p a h P ∧ ¬ Exact 1 p a h P) ↔ 3 ≤ h := by
  obtain ⟨one,_,full⟩ := arithmetic_transfer pr da hh
  simp only [one,full,(single_count hh).2.2,(all_count h).2.2]
  rw [← first_gap h]
  unfold Single
  grind

theorem no_joint_operation_needed (a : Int) (b : Nat) :
    Realizes a b separate ↔
     Realizes a b (root 3 (n:=1) 0) ∧ Realizes a b (root 81 (n:=1) 0) := by
  exact independent 3 a b (root 3 0) (root 81 0)
end Splitting.Actions.Witness
