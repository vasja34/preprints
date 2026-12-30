import Mathlib.Algebra.Group.Subgroup.Basic

namespace Hidden

variable {G : Type} [AddCommGroup G] {ι : Type}

/-- sec:observer|Every allowed map sends each tuple in the subgroup back into it -/
def stable (E : Set (G → G)) (H : AddSubgroup (ι → G)) : Prop :=
  ∀ S ∈ E, ∀ v ∈ H, (fun i => S (v i)) ∈ H

/-- thm:orbit|A single common operation for every slot of each given tuple -/
theorem matching (E : Set (G → G)) (T : G → G)
    (one : id ∈ E) (zero : (fun _ => 0) ∈ E)
    (plus : ∀ S ∈ E, ∀ U ∈ E, (fun x => S x + U x) ∈ E)
    (neg : ∀ S ∈ E, (fun x => -S x) ∈ E)
    (comp : ∀ S ∈ E, ∀ U ∈ E, (fun x => S (U x)) ∈ E) :
    (∀ H : AddSubgroup (ι → G), stable E H → ∀ v ∈ H, (fun i => T (v i)) ∈ H) ↔
      ∀ v : ι → G, ∃ S ∈ E, ∀ i, T (v i) = S (v i) := by
  constructor
  · intro test v
    let H : AddSubgroup (ι → G) := {
      carrier := {w | ∃ S ∈ E, ∀ i, w i = S (v i)}
      zero_mem' := ⟨_,zero,fun _ => rfl⟩
      add_mem' := by
        rintro w u ⟨S,hs,hw⟩ ⟨U,hu,hv⟩
        exact ⟨_,plus S hs U hu,fun i => congrArg₂ (· + ·) (hw i) (hv i)⟩
      neg_mem' := by
        rintro w ⟨S,hs,hw⟩
        exact ⟨_,neg S hs,fun i => congrArg Neg.neg (hw i)⟩ }
    have closed : stable E H := by
      rintro S hs w ⟨U,hu,hw⟩
      exact ⟨_,comp S hs U hu,fun i => congrArg S (hw i)⟩
    exact test H closed v ⟨_,one,fun _ => rfl⟩
  · intro matchOne H closed v hv
    obtain ⟨S,hs,h⟩ := matchOne v
    exact (funext h).symm ▸ closed S hs v hv

end Hidden
