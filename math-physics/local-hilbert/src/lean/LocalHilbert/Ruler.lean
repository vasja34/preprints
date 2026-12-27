module

public import LocalHilbert.Basis

/-! A single measurement family survives pair-dependent computations. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open SymplecticTomography SymplecticTomography.MarkedPaths
open scoped NNReal ENNReal Classical
variable (A : ArithmeticGaussianGeometry)
open Finset
variable {k : ℕ} {I : Block}

def raw (e : Word I ≃ Vec k × Vec k) (B : Mat k) := indicator A (ask e B)

theorem raw_on (e : Word I ≃ Vec k × Vec k) (B : Mat k) :
    On A I (raw A e B) :=
  ⟨_, PartitionPath.zero_le_one_move (ask_on e B), rfl⟩

theorem relabel (e f : Word I ≃ Vec k × Vec k) :
    ∃ g : renamingGroup MixedAlphabetIndex,
      ∀ B, A.actFiltration g (raw A e B) = raw A f B := by
  obtain ⟨g,hg,hw⟩ := move_identity_null_condition I (f.trans e.symm)
  let u : renamingGroup MixedAlphabetIndex := ⟨g.symm, I, hg.fderiv_identity⟩
  have he (w) : e (read I (g w)) = f (read I w) := by
    have hh : read I (g w) = e.symm (f (read I w)) := funext (hw w)
    rw [hh,e.apply_symm_apply]
  refine ⟨u,fun B => ?_⟩
  have hp : SamplePartition.move u.val (ask e B) = ask f B := by
    apply Setoid.ext
    intro x y
    change question B (e (read I (g x))) = question B (e (read I (g y))) ↔
      question B (f (read I x)) = question B (f (read I y))
    rw [he,he]
  rw [raw,indicator,A.move_identity u ⟨I,PartitionPath.zero_le_one_move (ask_on e B)⟩,
    PartitionPath.move_identity_partition_path,hp]
  rfl

theorem raw_measure (h : Binary I) (n : I.card = 2*k) (e : Word I ≃ Vec k × Vec k)
    (B D : Mat k) :
    radius (raw A e B)^2 = k * Real.log 2 ∧
    dist (raw A e B) (raw A e D)^2 = 2 * rank (B-D) * Real.log 2 := by
  obtain ⟨d,f,hB,hD⟩ := coordinates h n B D
  obtain ⟨g,hg⟩ := relabel A e f
  have hr := A.matrix_identity_renaming_group g (raw A e B) (raw A e B)
  have hd := (A.isometry_in_proof_gaussian_geometry g).dist_eq (raw A e B) (raw A e D)
  rw [hg,hg] at hd
  rw [hg,conePairing,conePairing,dist_self,dist_self] at hr
  have hm : (d.C ∪ d.P).card = k := by
    rw [card_union_of_disjoint (Disjoint.mono_right subset_union_left d.outside),
      d.cdim,d.pdim,add_comm,dimensions]
  have hk : radius (raw A f B)^2 = k * Real.log 2 := by
    rw [raw,hB,coor_norm A (binary_sub h (union_subset d.inC d.inP)),hm]
  refine ⟨by linarith only [hr,hk],?_⟩
  rw [← hd,raw,raw,hB,hD,strip A d.outside d.separate
    (binary_sub h d.inP) (binary_sub h d.inQ),d.pdim,d.qdim]
  ring

end LocalHilbert
