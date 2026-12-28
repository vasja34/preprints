module

public import PathFactorization.Words

/-! Independent copies use the same letter for every threshold. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open ArithmeticProofFramework ArithmeticProofFramework.DisjointUnusedSectionVarsTheory
open ArithmeticProofFramework.RenamingMemFinsetImageTheory ArithmeticProofFramework.ElimCondition
open scoped Classical

variable {I J : Support} {X Y : Type}

theorem fresh_copy (A : Alphabet I X) (B : Alphabet J Y) (hd : Disjoint I J)
    {x : Label} {P : Chain (X × Y)} (hx : (A.combine B hd).carries P x) :
    ∃ (K : Support) (C : Alphabet K ((X × Y) × Y))
      (g : renamingGroup MixedAlphabetIndex) (S : Support), Disjoint S I ∧ Renaming g.val S ∧
      C.carries (Table.lifted P Y) x ∧ C.carries (Table.swapped P) (x.move g.val) := by
  obtain ⟨σ,hs,_,hf,ht⟩ := ArithmeticProofFramework.n_identity_mixed_alphabet_index J I
  let L := J.image σ
  let S := J ∪ L
  have he : ∀ i, CoordinateAlphabet.size (σ i) = CoordinateAlphabet.size i :=
    fun i => congrArg (fun n : ℕ => n+2) (hs i)
  let g := equivPermEquiv σ he
  have hg : Renaming g S := renaming_equiv_perm he ht
  let C : Alphabet L Y :=
    { read := fun a => B.read (g.symm a)
      onto := B.onto.comp g.symm.surjective
      exact := fun a b => by
        rw [B.exact]
        change (coordinatePartition J).move g a b ↔ _
        rw [valuation_bound_identity_equiv_perm he J] }
  have hh : Disjoint S I := Finset.disjoint_union_left.mpr
    ⟨hd.symm,hf.mono_right Finset.subset_union_left⟩
  have hs' (n) (hn : n ∈ I) : σ n = n := ht _ (Finset.disjoint_right.mp hh hn)
  have hi : I.image σ = I :=
    (Finset.image_congr (g := fun n => n) (fun i h => hs' i h)).trans Finset.image_id'
  have hc : Disjoint (I ∪ L) J :=
    Finset.disjoint_union_left.mpr ⟨hd,hf.mono_right Finset.subset_union_right⟩
  have hm (a : Sample) : A.read (g.symm a) = A.read a := by
    apply (A.exact _ _).mpr
    refine valuation_bound_iff.mpr fun n hn => Fin.ext ?_
    exact label_eq a (hs' _ hn)
  have ho (a b : Sample) :
      outsidePartition (I ∪ J) (g.symm a) (g.symm b) ↔
        B.read a = B.read b ∧ outsidePartition (I ∪ J ∪ L) a b := by
    change (outsidePartition (I ∪ J)).move g a b ↔ _
    rw [move_eq_image he,Finset.image_union,hi,Alphabet.outside B hc,
      show I ∪ L ∪ J = I ∪ J ∪ L by ac_rfl]
  let E := (A.combine B hd).combine C hf.symm
  refine ⟨I ∪ J ∪ L,E,⟨g,S,hg⟩,S,hh,hg,
    Alphabet.carries_lifted _ C hx hf.symm,?_⟩
  intro t a b
  change x t (g.symm a) (g.symm b) ↔
    Table.swapped P t ((A.read a,B.read a),C.read a) ((A.read b,B.read b),C.read b) ∧ _
  rw [hx,ho]
  simp only [Alphabet.combine,hm]
  by_cases h : t ≤ 0
  · have heq : Table.swapped P t =
        Setoid.comap (fun z : (X × Y) × Y => (z.1.1,z.2)) (P t) ⊓
        Setoid.ker (fun z => z.1.2) := by rw [Table.swapped,ite_eq_left h]
    rw [heq]
    simp only [h,true_implies,← and_assoc]
    rfl
  · have heq : Table.swapped P t =
        Setoid.comap (fun z : (X × Y) × Y => (z.1.1,z.2)) (P t) := by
      rw [Table.swapped,ite_eq_right h,inf_top_eq]
    rw [heq]
    simp [h]
    rfl

end PathFactorization
