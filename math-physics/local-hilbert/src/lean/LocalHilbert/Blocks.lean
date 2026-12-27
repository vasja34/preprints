module

public import LocalHilbert.Coordinates

/-! Four disjoint blocks for a pair of questions. The unused block
records the kernel coordinate, so the change of words is a permutation. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open SymplecticTomography SymplecticTomography.MarkedPaths
open scoped NNReal ENNReal Classical
variable (A : ArithmeticGaussianGeometry)
open Finset
variable {k : ℕ} {I J : Block}

theorem fresh_word (I : Block) (n : ℕ) :
    ∃ J, Disjoint I J ∧ Binary J ∧ J.card = n := by
  let f (i : ℕ) : MixedAlphabetIndex := (0,nextSite I+i)
  have inj : Function.Injective f := fun _ _ h => Nat.add_left_cancel (congrArg Prod.snd h)
  refine ⟨(range n).image f,?_,?_,by rw [card_image_of_injective _ inj,card_range]⟩
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨s,_,rfl⟩ := mem_image.mp hj
    exact next_out I s hi
  · intro j hj
    obtain ⟨s,_,rfl⟩ := mem_image.mp hj
    rfl

def readPart (s : J ⊆ I) (w : Word I) : Word J := fun i => w ⟨i,s i.property⟩

theorem part_outcome (s : J ⊆ I) (w : Outcome) :
    readPart s (read I w) = read J w := rfl

def encode (J : Block) (U : Submodule Bit (Vec k)) (b : Binary J)
    (m : J.card = Module.finrank Bit U) : Word J ≃ U :=
  Fintype.equivOfCardEq (by
    rw [word_card b,m,Module.card_eq_pow_finrank (K := Bit) (V := U)]
    simp [Bit,ZMod.card])

structure Parts (I : Block) (c r : ℕ) where
  C : Block
  P : Block
  Q : Block
  Z : Block
  inC : C ⊆ I
  inP : P ⊆ I
  inQ : Q ⊆ I
  inZ : Z ⊆ I
  cdim : C.card = c
  pdim : P.card = r
  qdim : Q.card = r
  zdim : Z.card = c
  outside : Disjoint C (P ∪ Q)
  separate : Disjoint P Q
  cover : ∀ i ∈ I, i ∈ C ∨ i ∈ P ∨ i ∈ Q ∨ i ∈ Z

theorem parts_exist {c r : ℕ} (m : I.card = 2*(c+r)) : Nonempty (Parts I c r) := by
  obtain ⟨C,hC,tC⟩ := exists_subset_card_eq (s:=I) (n:=c) (by omega)
  have d₁ := card_sdiff_of_subset hC
  obtain ⟨P,hP,tP⟩ := exists_subset_card_eq (s:=I \ C) (n:=r) (by omega)
  have d₂ := card_sdiff_of_subset hP
  obtain ⟨Q,hQ,tQ⟩ := exists_subset_card_eq (s:=(I \ C) \ P) (n:=r) (by omega)
  have d₃ := card_sdiff_of_subset hQ
  have h₁ : I \ C ⊆ I := sdiff_subset
  have h₂ : (I \ C) \ P ⊆ I \ C := sdiff_subset
  refine ⟨C,P,Q,((I \ C) \ P) \ Q,hC,hP.trans h₁,hQ.trans (h₂.trans h₁),
    sdiff_subset.trans (h₂.trans h₁),tC,tP,tQ,by omega,?_,?_,?_⟩
  · exact Disjoint.mono_right (union_subset hP (hQ.trans h₂)) disjoint_sdiff
  · exact Disjoint.mono_right hQ disjoint_sdiff
  intro i hi
  by_cases a : i ∈ C
  · exact Or.inl a
  by_cases b : i ∈ P
  · exact Or.inr (Or.inl b)
  by_cases d : i ∈ Q
  · exact Or.inr (Or.inr (Or.inl d))
  exact Or.inr (Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨hi,a⟩,b⟩,d⟩)))

theorem part_ext {r c : ℕ} (b : Parts I c r) {w w' : Word I}
    (hc : readPart b.inC w = readPart b.inC w') (hp : readPart b.inP w = readPart b.inP w')
    (hq : readPart b.inQ w = readPart b.inQ w') (hz : readPart b.inZ w = readPart b.inZ w') :
    w = w' := by
  funext i
  rcases b.cover i i.property with h|h|h|h
  · exact congrFun hc ⟨i,h⟩
  · exact congrFun hp ⟨i,h⟩
  · exact congrFun hq ⟨i,h⟩
  · exact congrFun hz ⟨i,h⟩

end LocalHilbert
