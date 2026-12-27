module
public import SymplecticTomography.SignedAxes
public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.GaussianGeometry
@[expose] public section

/-! Construct a marked flat. Each signed coordinate has its own binary site.
Addition of paths is used only on disjoint supports. -/
noncomputable section
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open scoped NNReal

namespace SymplecticTomography.MarkedPaths

abbrev Block := Finset MixedAlphabetIndex
abbrev PathData := PartitionPath MixedAlphabetIndex
variable (A : GaussianGeometry ℚ) {α : Type} [DecidableEq α]

@[instance_reducible] def forward (I : Block) := PartitionPath.F (coordinatePartition I)
@[instance_reducible] def backward (I : Block) := PartitionPath.negativeStep ⊤ I

theorem forward_on (I : Block) : (forward I).IsFiltrationOn I :=
  PartitionPath.zero_le_one_move (show coordinatePartition I ≤ _ from le_rfl)

theorem backward_on (I : Block) : (backward I).IsFiltrationOn I :=
  PartitionPath.submodule_condition_block_copies (show coordinatePartition I ≤ _ from le_top)

theorem positive {I : Block} (h : I.Nonempty) : 0 < (forward I).norm := by
  refine lt_of_le_of_ne (PartitionPath.norm_nonneg_partition_path_norm _) (Ne.symm ?_)
  intro he
  have valid : (forward I).IsFinitelySupportedFiltration := ⟨_, forward_on I⟩
  have e := congrFun (valid.norm_eq_zero_iff.mp he) 1
  simp only [forward, PartitionPath.F, PartitionPath.zero, one_pos.not_ge, ↓reduceIte, le_refl] at e
  let low : SampleSpace MixedAlphabetIndex := fun _ => 0
  let high : SampleSpace MixedAlphabetIndex := fun i => ⟨1, CoordinateAlphabet.two_le i⟩
  have t : coordinatePartition I low high := by rw [e]; trivial
  obtain ⟨i,hi⟩ := h
  have d := congrFun (show (fun n : I => low n) = fun n : I => high n from t) ⟨i,hi⟩
  exact Nat.zero_ne_one (congrArg Fin.val d)

def Supported (I : Block) (z : A.M.F) := ∃ x : PathData, x.IsFiltrationOn I ∧ A.F x = z
def Marked (z : A.M.F) := ∃ x : PathData, x.IsFinitelySupportedFiltration ∧ A.F x = z

theorem origin (I : Block) : Supported A I 0 :=
  ⟨_,PartitionPath.aeval_iff_elim_inr,A.value_eq_zero_gaussian_geometry⟩

theorem stretch {I : Block} {z : A.M.F} (h : Supported A I z) (t : ℝ≥0) :
    Supported A I (t • z) := by
  obtain ⟨x,hx,rfl⟩ := h
  by_cases ht : t = 0
  · rw [ht,value_eq_zero_radial_metric_action]
    exact origin A I
  · exact ⟨_,hx.dilate_of_pos (show (0:ℝ) < t from NNReal.coe_pos.mpr (pos_of_ne_zero ht)),
      A.scale t x ht ⟨I,hx⟩⟩

structure Blocks (α : Type) where
  site : α → Block
  nonempty : ∀ i, (site i).Nonempty
  separate : Pairwise fun i j => Disjoint (site i) (site j)

def binary (α : Type) [Fintype α] : Blocks α where
  site i := {((0,(Fintype.equivFin α i).val) : MixedAlphabetIndex)}
  nonempty _ := Finset.singleton_nonempty _
  separate _ _ ne := Finset.disjoint_singleton.mpr fun e =>
    ne ((Fintype.equivFin α).injective (Fin.ext (congrArg Prod.snd e)))

def factor (I : Block) : ℝ≥0 :=
  ⟨(forward I).norm⁻¹,inv_nonneg.mpr (PartitionPath.norm_nonneg_partition_path_norm _)⟩

def up (I : Block) := factor I • A.F (forward I)
def down (I : Block) := factor I • A.F (backward I)

theorem opposite (I : Block) : up A I ⊞₂ down A I = 0 :=
  value_eq_zero_prod_mk_left_hn (A.valuation_bound_gaussian_geometry I) _

theorem unit {I : Block} (h : I.Nonempty) : radius (up A I) = 1 := by
  rw [up,valuation_identity_distance_under_scaling,(A.norm_identity ⟨I,forward_on I⟩).2]
  exact inv_mul_cancel₀ (positive h).ne'

def axes (b : Blocks α) : SignedAxes α A.M.F where
  pos i := up A (b.site i)
  neg i := down A (b.site i)
  opposite i := opposite A _
  pp i j := by
    split_ifs with e
    · subst j
      rw [matrix_eq_pow, unit A (b.nonempty i), one_pow]
    · rw [up,up,matrix_identity_zero_smul_metric_space_theory,
        A.matrix_eq_zero_gaussian_geometry (forward_on _) (forward_on _) (b.separate e),mul_zero]
  pn i j := by
    split_ifs with e
    · subst j
      rw [(matrix_identity_prod_mk_left_hn (opposite A _)).2.1,unit A (b.nonempty i),one_pow]
    · rw [up,down,matrix_identity_zero_smul_metric_space_theory,
        A.matrix_eq_zero_gaussian_geometry (forward_on _) (backward_on _) (b.separate e),mul_zero]
  nn i j := by
    split_ifs with e
    · subst j
      rw [matrix_eq_pow,(matrix_identity_prod_mk_left_hn (opposite A _)).1,unit A (b.nonempty i),one_pow]
    · rw [down,down,matrix_identity_zero_smul_metric_space_theory,
        A.matrix_eq_zero_gaussian_geometry (backward_on _) (backward_on _) (b.separate e),mul_zero]

variable (b : Blocks α)
theorem one_site (j : α) (t : ℝ) :
    Supported A (b.site j) ((axes A b).part j t) := by
  unfold SignedAxes.part
  split
  · exact stretch A (stretch A ⟨_,forward_on _,rfl⟩ _) _
  · exact stretch A (stretch A ⟨_,backward_on _,rfl⟩ _) _

theorem join (a : α → ℝ) (l : List α) (hl : l.Nodup) :
    Supported A (l.toFinset.biUnion b.site) ((axes A b).assemble a l) := by
  induction l with
  | nil => exact origin A _
  | cons j l ih =>
    obtain ⟨h,hn⟩ := List.nodup_cons.mp hl
    have hd : Disjoint (l.toFinset.biUnion b.site) (b.site j) := by
      refine (Finset.disjoint_biUnion_left ..).mpr fun i hi => b.separate ?_
      exact fun e => h (e ▸ List.mem_toFinset.mp hi)
    obtain ⟨x,hx,ex⟩ := ih hn
    obtain ⟨y,hy,ey⟩ := one_site A b j (a j)
    rw [List.toFinset_cons, Finset.biUnion_insert, Finset.union_comm, SignedAxes.assemble, ← ex, ← ey]
    exact ⟨_,hx.add hy hd,A.add _ _ _ _ hx hy hd⟩

theorem genuine [Fintype α] (a : EuclideanSpace ℝ α) :
    Marked A ((axes A b).embed a) := by
  obtain ⟨x,hx,he⟩ := join A b (fun i => a i) Finset.univ.toList (Finset.nodup_toList _)
  exact ⟨x,⟨_,hx⟩,he⟩

end SymplecticTomography.MarkedPaths
