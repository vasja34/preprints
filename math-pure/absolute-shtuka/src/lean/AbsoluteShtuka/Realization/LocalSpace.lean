module

public import AbsoluteShtuka.Realization.LocalAssembly
public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.InstCompleteSpaceSub

@[expose] public section


/- A complete substructure embeds as a closed subset even when rel can be infinite. -/
noncomputable section
namespace AbsoluteShtuka.Realization.Domain
open ArithmeticProofFramework ArithmeticProofFramework.ClosedSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem Filter Topology
open scoped ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory ENNReal
variable {i : Type} [Fintype i]

theorem complete_image {M N : CompleteMeasuredSubmoduleSystem.{0} ℤ}
    (f : M.toSubmoduleSystem.Sub i → N.toSubmoduleSystem.Sub i)
    (h : ∀ X Y, N.rel (f X) (f Y) = M.rel X Y) :
    IsClosed (Set.range f) := by
  have iso : Isometry f := fun X Y => by
    rw [EMetricSpaceEqOfEdistEqZeroTheory.edist_eq_rel,EMetricSpaceEqOfEdistEqZeroTheory.edist_eq_rel,h,h]
  exact iso.isClosedEmbedding.isClosed_range

structure Family (T : ClosedSubmoduleSystem) where
  parts : ∀ i [Fintype i], Set (T.Sub i)
  linear : SubBotInfAppData (M:=T.toSubmoduleSystem) parts
  contains : ∀ i [Fintype i], ↑(T.C i) ⊆ parts i
  closed : ∀ i [Fintype i], IsClosed (parts i)

variable (T : ClosedSubmoduleSystem)
def parts (i : Type) [Fintype i] := ⋂ D : Family T, D.parts i

def least : Family T where
  parts := parts T
  linear := by
    constructor
    · intro j _
      exact Set.mem_iInter.mpr fun D => D.linear.bot j
    · intro j _ X Y x y
      exact Set.mem_iInter.mpr fun D => D.linear.inf (Set.mem_iInter.mp x D) (Set.mem_iInter.mp y D)
    · intro j _ X Y x y
      exact Set.mem_iInter.mpr fun D => D.linear.sup (Set.mem_iInter.mp x D) (Set.mem_iInter.mp y D)
    · intro j k _ _ t X x
      exact Set.mem_iInter.mpr fun D => D.linear.map t (Set.mem_iInter.mp x D)
    · intro j k _ _ t X x
      exact Set.mem_iInter.mpr fun D => D.linear.comap t (Set.mem_iInter.mp x D)
  contains j _ _ h := Set.mem_iInter.mpr fun D => D.contains j h
  closed j _ := isClosed_iInter fun D => D.closed j

abbrev core := (least T).linear.linearIndependentEqInl
abbrev inc := (least T).linear.finsetInclusion
abbrev up (X : (core T).Sub i) := (inc T).app i X

theorem image (i) [Fintype i] : Set.range (up T (i:=i)) = parts T i :=
  (least T).linear.range_inclusion_app

theorem inject : Function.Injective (up T (i:=i)) :=
  fun _ _ h => Subtype.ext (congrArg (fun v : T.Sub i => v.val) h)

def pack (X : T.Sub i) (h : X ∈ parts T i) : (core T).Sub i :=
  ⟨X.1,(SubBotInfAppData.ring_hom_iff_bind (C:=(least T).parts) X).2 h⟩

theorem mem (X : (core T).Sub i) : up T X ∈ parts T i :=
  (image T i) ▸ Set.mem_range_self X

def space : CompleteMeasuredSubmoduleSystem.{0} ℤ where
  toSubmoduleSystem := core T
  rel X Y := T.rel (up T X) (up T Y)
  rel_eq_zero_of_le h := T.rel_eq_zero_of_le h
  rel_inf X Y := T.rel_inf (up T X) (up T Y)
  rel_add h k := T.rel_add h k
  rel_map t X Y := T.rel_map t (up T X) (up T Y)
  strict h := T.strict h
  complete := by
    constructor
    · intro j _ A h b
      obtain ⟨X,hX,t⟩ := T.complete.up (fun n => up T (A n)) (fun _ _ l => h l) b
      have e : X ∈ parts T j := ((least T).closed j).mem_of_tendsto
        (EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mpr (by simp only [hX,zero_add]; exact t))
        (Eventually.of_forall (fun n => mem T (A n)))
      exact ⟨pack T X e,hX,t⟩
    · intro j _ A h b
      obtain ⟨X,hX,t⟩ := T.complete.down (fun n => up T (A n)) (fun _ _ l => h l) b
      have e : X ∈ parts T j := ((least T).closed j).mem_of_tendsto
        (EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mpr (by simp only [hX,add_zero]; exact t))
        (Eventually.of_forall (fun n => mem T (A n)))
      exact ⟨pack T X e,hX,t⟩

#print axioms complete_image
#print axioms least
#print axioms image
#print axioms space
end AbsoluteShtuka.Realization.Domain
