module

public import PathFactorization.Independence
import Mathlib.Tactic.FinCases

/-! A single block, two copies, and no independent relabelling between columns. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open ArithmeticProofFramework.FiniteMassSubmoduleSystem
open scoped Classical NNReal

variable {I : Support}

def Twin.twice (T : Twin I) : BlockCopies 1 where
  I _ := I
  pairwise_disjoint_blocks _ _ h := False.elim (h (Subsingleton.elim _ _))
  q _ := 2
  pos _ := by decide
  g _ k := if k = 0 then 1 else T.g
  I' _ k := if k = 0 then I else T.J
  move_coordinatePartition := by
    intro j k
    split_ifs
    · rfl
    · exact T.inner
  move_outsidePartition := by
    intro j k
    split_ifs
    · rfl
    · exact T.outer
  pairwise_disjoint_copies := by
    rintro ⟨i,j⟩ ⟨k,l⟩ hn
    fin_cases i
    fin_cases k
    fin_cases j <;> fin_cases l
    · exact False.elim (hn rfl)
    · exact T.disjoint
    · exact T.disjoint.symm
    · exact False.elim (hn rfl)

def halfRoot : ℝ≥0 := ⟨1/√2,by positivity⟩

theorem half_root_pos : 0 < halfRoot := NNReal.coe_pos.mp (show 0 < (1:ℝ)/√2 by positivity)
theorem half_root_sq : (halfRoot:ℝ)^2 = 1/2 := by
  change ((1:ℝ)/√2)^2 = 1/2
  rw [div_pow,Real.sq_sqrt (by norm_num),one_pow]

theorem append_empty (x : Label) : x.add PartitionPath.zero = x := by
  funext t
  simp only [PartitionPath.add,PartitionPath.zero,PartitionPath.F,ite_self]
  split_ifs <;> simp

theorem alone (x : Label) : PartitionPath.listSum (List.ofFn (fun _ : Fin 1 => x)) = x := by
  simp [PartitionPath.listSum,List.ofFn_succ,append_empty]

variable (B : GaussianGeometry ℚ)

def double (T : Twin I) (x : B.M.F) :=
  halfRoot • (x ⊞₂ B.actFiltration T.g x)

theorem on_label (T : Twin I) {x : Label} (hx : x.IsFiltrationOn I) :
    B.F (T.twice.pow (fun _ => x)) = double B T (B.F x) := by
  have he : T.twice.pow (fun _ => x) = (x.add (x.move T.g.val)).dilate (halfRoot:ℝ) := by
    simp only [BlockCopies.pow,Twin.twice,List.ofFn_succ,List.ofFn_zero,PartitionPath.listSum,
      List.foldr_cons,List.foldr_nil,append_empty]
    norm_num [halfRoot]
    rfl
  have hm := hx.move T.inner T.outer
  rw [he,B.scale halfRoot _ half_root_pos.ne' ⟨_,hx.add hm T.disjoint⟩,
    B.add _ _ _ _ hx hm T.disjoint, double,B.move_identity T.g ⟨_,hx⟩]

abbrev Mark (I : Support) := {x : Label // x.IsFiltrationOn I}
abbrev Slot (I : Support) := Option (Mark I × ℝ)

def entry : Slot I → Mark I
  | none => ⟨PartitionPath.zero,PartitionPath.aeval_iff_elim_inr⟩
  | some p => p.1

def heightOf : Slot I → ℝ
  | none => 0
  | some p => p.2

def source (I : Support) (s : Slot I) : B.M.Sub Unit :=
  (B.F (entry s).val).step (heightOf s)

def copied (T : Twin I) (s : Slot I) : B.M.Sub Unit :=
  (double B T (B.F (entry s).val)).step (heightOf s)

theorem original_top (I : Support) : source B I none = ⊤ := by
  change (B.F PartitionPath.zero).step 0 = ⊤
  rw [B.value_eq_zero_gaussian_geometry]
  exact ite_eq_left le_rfl

theorem copied_top (T : Twin I) : copied B T none = ⊤ := by
  change (double B T (B.F PartitionPath.zero)).step 0 = ⊤
  rw [double,B.value_eq_zero_gaussian_geometry,B.exists_filter,box_eq_top,
    value_eq_zero_distance_under_scaling]
  exact ite_eq_left le_rfl

theorem source_range (I : Support) : Set.range (source B I) = marksOn B I := by
  ext S
  exact ⟨fun ⟨s,hs⟩ => ⟨_,_,⟨I,(entry s).property⟩,(entry s).property,hs.symm⟩,
    fun ⟨x,t,_,hx,h⟩ => ⟨some (⟨x,hx⟩,t),h.symm⟩⟩

theorem synchronous (T : Twin I) : SameTests B.M (source B I) (copied B T) := by
  intro ι κ _ _ a t
  have h := B.power T.twice t (fun i _ => (entry (a i)).val)
    (fun i => heightOf (a i)) (fun i _ => (entry (a i)).property)
  have hl (i : ι) := on_label B T (entry (a i)).property
  simp only [hl,alone] at h
  exact h.symm

end PathFactorization
