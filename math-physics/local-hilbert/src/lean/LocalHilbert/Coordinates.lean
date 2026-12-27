module

public import LocalHilbert.Sites
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.RenamingGroup

/-! Coordinate indicators, entropy, and exact removal of a common block. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open SymplecticTomography SymplecticTomography.MarkedPaths
open scoped NNReal ENNReal Classical
variable (A : ArithmeticGaussianGeometry)
open Finset

abbrev Outcome := SampleSpace MixedAlphabetIndex
abbrev Event := SamplePartition MixedAlphabetIndex
abbrev Word (I : Block) := (n : I) → Fin (CoordinateAlphabet.size n.val)
def read (I : Block) (x : Outcome) : Word I := fun n => x n
def Binary (I : Block) : Prop := ∀ i ∈ I, CoordinateAlphabet.size i = 2

variable {I J : Block}

theorem binary_sub (h : Binary J) (s : I ⊆ J) : Binary I := fun i hi => h i (s hi)

theorem word_card (h : Binary I) : Fintype.card (Word I) = 2^I.card := by
  unfold Word
  rw [Fintype.card_pi]
  have he (n : I) : CoordinateAlphabet.size n.val = 2 := h n n.property
  simp [he]

theorem read_extend (a : Word I) : read I (extendByZero I a) = a := by
  funext n
  simp [read,extendByZero,n.property]

theorem coor_iff (x y : Outcome) :
    coordinatePartition I x y ↔ ∀ i ∈ I, x i = y i := by
  change read I x = read I y ↔ _
  exact ⟨fun e i hi => congrFun e ⟨i,hi⟩,fun h => funext fun i => h i i.property⟩

theorem coor_union (I J : Block) :
    coordinatePartition (I ∪ J) = coordinatePartition I ⊓ coordinatePartition J := by
  refine Setoid.ext fun x y => ?_
  change coordinatePartition (I ∪ J) x y ↔ coordinatePartition I x y ∧ coordinatePartition J x y
  rw [coor_iff,coor_iff,coor_iff]
  simp [or_imp,forall_and]

theorem entropy (h : Binary I) : partitionEntropy I (coordinatePartition I) =
    I.card * Real.log 2 := by
  have uni (a : Word I) :
      (univ.filter fun b : Word I => coordinatePartition I (extendByZero I a)
        (extendByZero I b)) = {a} := by
    ext b
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    change (read I (extendByZero I a) = read I (extendByZero I b)) ↔ b = a
    rw [read_extend,read_extend,eq_comm]
  unfold partitionEntropy
  simp_rw [uni,dens_singleton]
  rw [expect_const univ_nonempty,word_card h]
  push_cast
  rw [Real.log_inv,neg_neg,Real.log_pow]

def indicator (U : Event) := A.F (PartitionPath.F U)

theorem coor_norm (h : Binary I) :
    radius (indicator A (coordinatePartition I))^2 = I.card * Real.log 2 := by
  have hp : (PartitionPath.F (coordinatePartition I)).IsFiltrationOn I :=
    PartitionPath.zero_le_one_move le_rfl
  rw [indicator,(A.norm_identity ⟨I,hp⟩).2,hp.norm_eq_valuation_bound,
    (PartitionPath.entropy_pairing_of_le (show (coordinatePartition I).IsSupportedOn I
      from le_rfl) le_rfl).2,entropy h]

theorem union_indicator (hd : Disjoint I J) :
    indicator A (coordinatePartition (I ∪ J)) =
      indicator A (coordinatePartition I) ⊞₂ indicator A (coordinatePartition J) := by
  have he : PartitionPath.F (coordinatePartition (I ∪ J)) = (forward I).add (forward J) := by
    funext t
    simp only [PartitionPath.add,forward,PartitionPath.F,coor_union]
    split_ifs <;> simp
  rw [indicator,he,A.add I J _ _ (forward_on _) (forward_on _) hd]
  rfl

theorem strip {C P Q : Block} (hc : Disjoint C (P ∪ Q)) (hd : Disjoint P Q)
    (hp : Binary P) (hq : Binary Q) :
    dist (indicator A (coordinatePartition (C ∪ P)))
      (indicator A (coordinatePartition (C ∪ Q)))^2 =
        (P.card+Q.card : ℝ) * Real.log 2 := by
  have hs (R : Block) (hh : R ⊆ P ∪ Q) :
      On A (P ∪ Q) (indicator A (coordinatePartition R)) :=
    ⟨_,(forward_on R).elim_condition_mono_finite hh,rfl⟩
  have h : On A C (indicator A (coordinatePartition C)) := ⟨_,forward_on C,rfl⟩
  rw [union_indicator A (Disjoint.mono_right subset_union_left hc),
    union_indicator A (Disjoint.mono_right subset_union_right hc),
    translated h (hs P subset_union_left) (hs Q subset_union_right) hc,integrable_on_eq_ioi,
    coor_norm A hp,coor_norm A hq]
  have e : conePairing (indicator A (coordinatePartition P)) (indicator A (coordinatePartition Q)) = 0 :=
    A.matrix_eq_zero_gaussian_geometry (forward_on _) (forward_on _) hd
  rw [e]
  ring

end LocalHilbert
