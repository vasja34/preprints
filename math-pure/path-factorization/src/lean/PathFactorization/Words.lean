module

public import PathFactorization.Compact
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.EquivPerm

/-! Unlabelled finite alphabets. The transport law is applied only after verifying
the alphabet and both threshold conventions for the very same filtration. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open ArithmeticProofFramework ArithmeticProofFramework.DisjointUnusedSectionVarsTheory
open ArithmeticProofFramework.RenamingMemFinsetImageTheory ArithmeticProofFramework.ElimCondition
open scoped Classical

abbrev Sample := SampleSpace MixedAlphabetIndex

structure Alphabet (I : Support) (X : Type) where
  read : Sample → X
  onto : Function.Surjective read
  exact : ∀ a b, read a = read b ↔ coordinatePartition I a b

namespace Alphabet
variable {I J : Support} {X Y : Type} (A : Alphabet I X) (B : Alphabet J Y)

def usual (I : Support) : Alphabet I (Word I) where
  read := restrictImpl I
  onto a := ⟨extendByZero I a,restrict_eq_a _⟩
  exact _ _ := Iff.rfl

theorem combine_onto (hd : Disjoint I J) :
    Function.Surjective (fun ω => (A.read ω,B.read ω)) := by
  rintro ⟨x,y⟩
  obtain ⟨a,rfl⟩ := A.onto x
  obtain ⟨b,rfl⟩ := B.onto y
  let ω := fun n => if n ∈ I then a n else b n
  refine ⟨ω,Prod.ext ((A.exact ω a).mpr (valuation_bound_iff.mpr fun _ h => ite_eq_left h))
    ((B.exact ω b).mpr (valuation_bound_iff.mpr fun _ h => ?_))⟩
  exact ite_eq_right (Finset.disjoint_right.mp hd h)

def combine (hd : Disjoint I J) : Alphabet (I ∪ J) (X × Y) where
  read ω := (A.read ω,B.read ω)
  onto := combine_onto A B hd
  exact a b := by
    simp only [Prod.mk.injEq,A.exact,B.exact,valuation_bound_iff,Finset.mem_union]
    exact ⟨fun h n hn => hn.elim (h.1 n) (h.2 n),fun h =>
      ⟨fun n hn => h n (.inl hn),fun n hn => h n (.inr hn)⟩⟩

def carries (P : Chain X) (x : Label) : Prop :=
  ∀ t a b, x t a b ↔ P t (A.read a) (A.read b) ∧ (t ≤ 0 → outsidePartition I a b)

theorem produces {x : Label} (h : x.IsFiltrationOn I) :
    ∃ P, Stair P ∧ A.carries P x := by
  choose f hf using A.onto
  let R := x.restrict I
  let P := fun t => Setoid.comap f (R t)
  have H := of_apply_valuation_bound h
  have hs : Stair P := by
    refine ⟨fun _ _ ht _ _ hab => H.mono ht hab,H.of_applyInProof.map (Setoid.comap f),?_,?_⟩
    · obtain ⟨t,ht⟩ := H.low
      refine ⟨t,eq_bot_iff.mpr fun i j hij => ?_⟩
      have he := (A.exact (f i) (f j)).mpr (ht hij)
      rw [hf,hf] at he
      exact he
    · obtain ⟨t,ht⟩ := H.high
      exact ⟨t,by unfold P R; rw [ht]; rfl⟩
  refine ⟨P,hs,fun t a b => ?_⟩
  have he (a : Sample) : R t (f (A.read a)) a :=
    H.on t ((A.exact _ _).mp (hf _))
  have eq : P t (A.read a) (A.read b) ↔ R t a b :=
    ⟨fun h' => (R t).trans ((R t).symm (he a)) ((R t).trans h' (he b)),
      fun h' => (R t).trans (he a) ((R t).trans h' ((R t).symm (he b)))⟩
  rw [eq]
  by_cases ht : t ≤ 0
  · rw [h.neg t ht]
    simp only [ht,true_implies]
    rfl
  · have hh : R t = x t := sup_eq_left.mpr (h.pos t (not_le.mp ht))
    rw [hh]
    simp [ht]

theorem carries_extend {P : Chain (Word I)} :
    (usual I).carries P (extend I P) := by
  intro t a b
  by_cases h : t ≤ 0
  · have he : extend I P t = Setoid.comap (restrictImpl I) (P t) ⊓ outsidePartition I :=
      ite_eq_left h
    rw [he]
    simp only [h,true_implies]
    rfl
  · have he : extend I P t = Setoid.comap (restrictImpl I) (P t) := ite_eq_right h
    rw [he]
    simp [h,usual]
    rfl

theorem outside {a b : Sample} (hd : Disjoint I J) :
    outsidePartition I a b ↔ B.read a = B.read b ∧ outsidePartition (I ∪ J) a b := by
  rw [B.exact,iff_elim_condition,valuation_bound_iff,iff_elim_condition]
  exact ⟨fun h => ⟨fun n hn => h n (Finset.disjoint_right.mp hd hn),
    fun n hn => h n (fun hi => hn (Finset.mem_union_left _ hi))⟩, fun h n hn => by
      by_cases hj : n ∈ J
      · exact h.1 n hj
      exact h.2 n (by simp [hn,hj])⟩

theorem carries_lifted {x : Label} {P : Chain X} (h : A.carries P x)
    (hd : Disjoint I J) : (A.combine B hd).carries (Table.lifted P Y) x := by
  intro t a b
  rw [h]
  by_cases ht : t ≤ 0
  · have he : Table.lifted P Y t = Setoid.comap Prod.fst (P t) ⊓ Setoid.ker Prod.snd := by
      rw [Table.lifted,ite_eq_left ht]
    rw [he,outside B hd]
    simp only [ht,true_implies,← and_assoc]
    rfl
  · have he : Table.lifted P Y t = Setoid.comap Prod.fst (P t) := by
      rw [Table.lifted,ite_eq_right ht,inf_top_eq]
    rw [he]
    simp [ht,combine]
    rfl

end Alphabet

theorem section_stair {X W : Type} {P : Chain (X × W)} (hs : Stair P) (w : W) :
    Stair (Table.sectionChain P w) := by
  refine ⟨fun _ _ ht _ _ h => hs.monotone ht h,hs.changes.map (fun p => Information.slice p w),?_,?_⟩
  · obtain ⟨a,ha⟩ := hs.low
    refine ⟨a,eq_bot_iff.mpr fun i j hij => ?_⟩
    change P a (i,w) (j,w) at hij
    rw [ha] at hij
    exact congrArg Prod.fst (show (i,w) = (j,w) from hij)
  · obtain ⟨a,ha⟩ := hs.high
    exact ⟨a,by rw [Table.sectionChain,ha]; rfl⟩

end PathFactorization
