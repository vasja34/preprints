module

public import PathFactorization.RankMap
public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.SublatticeBotTopIciData

/-! Extend the separate product law to the closed one-column lattices. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice
open ArithmeticProofFramework.RadialMetricAction
open ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem

variable {M : System}

def closedCuts (M : System) (D : Set (M.Sub Unit)) : Sublattice (M.Sub Unit) :=
  let h := submodule_system_gt_closed (M := M) D
  ⟨M.genClosure D Unit, fun _ a _ b => h.sup _ a _ b, fun _ a _ b => h.inf _ a _ b⟩

theorem closed_top (M : System) (D : Set (M.Sub Unit)) : ⊤ ∈ closedCuts M D := by
  rw [show (⊤ : M.Sub Unit) = (into M D).app Unit ⊤ from (into M D).app_eq_top.symm]
  exact range_identity_gen_closure.le (Set.mem_range_self _)

theorem extend_mul (M : System) (hm : M.mass = 1) {D : Set (M.Sub Unit)}
    {x y : M.Sub Unit} (hx : x ∈ M.genClosure D Unit)
    (h : ∀ a, GeneratedBy D Unit a → val (a ⊓ y) = val a * val y) :
    val (x ⊓ y) = val x * val y := by
  have hy : |val y| ≤ 1 := by
    rw [abs_of_nonneg (L2Filtration.padic_val_rat_nonneg _)]
    exact (strict_monotone_le (le_top : y ≤ ⊤)).trans_eq hm
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  obtain ⟨a,ha,hd⟩ := hx (ε/2) (half_pos hε)
  have he := (sub_bound (x ⊓ y) (a ⊓ y)).trans (rel_identity_add_le_add_le x a y)
  have hf : |val x * val y - val a * val y| ≤ rankDistance x a := by
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans (sub_bound _ _)
  rw [h a ha] at he
  exact (abs_sub_le _ (val a * val y) _).trans (by rw [abs_sub_comm (val a * val y)]; linarith)

variable (B : GaussianGeometry ℚ)

def marksOn (I : Support) := stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration B.F I

theorem independent (hm : IndependentRanksMultiply PartitionPath.IsFinitelySupportedFiltration B.F)
    {I J : Support} (hd : Disjoint I J) : SublatticeBotTopIciData
      (closedCuts B.M (marksOn B I)) (closedCuts B.M (marksOn B J)) := by
  refine ⟨(submodule_system_gt_closed _).bot _,closed_top _ _,
    (submodule_system_gt_closed _).bot _,closed_top _ _,?_⟩
  intro x hx y hy
  apply extend_mul B.M B.mass hx
  intro a ha
  rw [inf_comm,mul_comm]
  apply extend_mul B.M B.mass hy
  intro b hb
  rw [inf_comm,mul_comm]
  have hh := FiniteMassSubmoduleSystem.Indep.rank_inf_pow (M := B.M) (hm.p_eq_zero hd) (SubmoduleSystem.submodule_system_gt _)
    (SubmoduleSystem.submodule_system_gt _) (S:=a) ha (U:=b) hb
  simpa only [SubmoduleSystem.Sub.n_identity,sub_card_eq] using hh

structure Twin (I : Support) where
  J : Support
  g : renamingGroup MixedAlphabetIndex
  disjoint : Disjoint I J
  inner : (coordinatePartition I).move g.val = coordinatePartition J
  outer : (outsidePartition I).move g.val = outsidePartition J

theorem twin_exists (I : Support) : Nonempty (Twin I) := by
  obtain ⟨σ,h,_,hd,hf⟩ := ArithmeticProofFramework.n_identity_mixed_alphabet_index I I
  have he : ∀ i, CoordinateAlphabet.size (σ i) = CoordinateAlphabet.size i :=
    fun i => congrArg (fun n : ℕ => n+2) (h i)
  open RenamingMemFinsetImageTheory in
    exact ⟨⟨I.image σ,⟨equivPermEquiv σ he,_,renaming_equiv_perm he hf⟩,
      (hd.mono_right Finset.subset_union_left).symm,valuation_bound_identity_equiv_perm he I,
      move_eq_image he I⟩⟩


def Inside (I : Support) (x : B.M.F) : Prop :=
  ∀ a, x.step a ∈ B.M.genClosure (marksOn B I) Unit

theorem twin_inside {I : Support} (T : Twin I) {x : B.M.F} (hx : Inside B I x) :
    Inside B T.J (B.actFiltration T.g x) := by
  intro a
  have hr : SubAppCondition (M:=B.M) (N:=B.M) (B.act.hom T.g) := B.rank_act T.g
  refine genClosure.e_nn_real_identity hr ?_ (hx a)
  rintro _ ⟨p,b,hp,hi,rfl⟩
  have hk := hi.move T.inner T.outer
  rw [B.act_step_eq_step_move T.g p b hp]
  exact a_membership_gen_closure (.gen ⟨_,b,⟨T.J,hk⟩,hk,rfl⟩)

theorem twin_joint {I : Support} (T : Twin I) (x y : B.M.F) :
    L2Filtration.jointRankMeasure (B.actFiltration T.g x) (B.actFiltration T.g y) =
      L2Filtration.jointRankMeasure x y :=
  rank_map (M:=B.M) (N:=B.M) _ (B.rank_act T.g) x y

theorem convolution (hm : IndependentRanksMultiply PartitionPath.IsFinitelySupportedFiltration B.F)
    {I : Support} (T : Twin I) {x y : B.M.F} (hx : Inside B I x) (hy : Inside B I y) :
    L2Filtration.jointRankMeasure (x ⊞₂ B.actFiltration T.g x) (y ⊞₂ B.actFiltration T.g y) =
      ((L2Filtration.jointRankMeasure x y).prod (L2Filtration.jointRankMeasure x y)).map
        (fun p => p.1+p.2) := by
  have h := (independent B hm T.disjoint).prod_identity_gaussian_models
    (y:=x) (z:=B.actFiltration T.g x) (y':=y) (z':=B.actFiltration T.g y)
    hx (twin_inside B T hx) hy (twin_inside B T hy)
  rwa [twin_joint] at h

theorem double_distance (hm : IndependentRanksMultiply PartitionPath.IsFinitelySupportedFiltration B.F)
    {I : Support} (T : Twin I) {x y : B.M.F} (hx : Inside B I x) (hy : Inside B I y)
    (hc : x.firstMoment = y.firstMoment) :
    dist (x ⊞₂ B.actFiltration T.g x) (y ⊞₂ B.actFiltration T.g y) ^ 2 = 2 * dist x y ^ 2 := by
  have h := (independent B hm T.disjoint).dist_identity_sublattice_bot_top_ici_data
    (y:=x) (z:=B.actFiltration T.g x) (y':=y) (z':=B.actFiltration T.g y)
    hx (twin_inside B T hx) hy (twin_inside B T hy) B.mass hc
  rwa [(B.isometry_in_proof_gaussian_geometry T.g).dist_eq,← two_mul] at h

end PathFactorization
