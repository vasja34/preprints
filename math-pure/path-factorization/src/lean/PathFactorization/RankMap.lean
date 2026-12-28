module

public import PathFactorization.Omega
public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.GenClosure
public import ArithmeticFoundation.GaussianModels.CentralLimitModels.MatrixEqUniv

/-! An equality of all matrix tests transports pairs of filtrations in the
generated system. All columns use the same copy map. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.L2Filtration
open scoped Classical NNReal

abbrev System := FiniteMassSubmoduleSystem.{0} ℚ
variable {M N : System} {T : Type}

def SameTests (M : System) (U V : Option T → M.Sub Unit) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι ℚ),
    rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) (U (a i))) =
    rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) (V (a i)))

abbrev into (M : System) (D : Set (M.Sub Unit)) := M.genGenClosure D
abbrev inclusion (M : System) (D : Set (M.Sub Unit)) :=
  mapFiltration (into M D) (gen_in_proof_gen_closure Unit)

theorem rank_map (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) (h : SubAppCondition
    (M := M) (N := N) φ) (x y : M.F) :
    jointRankMeasure (mapFiltration φ (h Unit) x) (mapFiltration φ (h Unit) y) =
    jointRankMeasure x y := by
  refine measure_identity _ _ fun a b => ?_
  rw [joint_rank_measure_ici_prod_ici]
  change rank (M := M) _ = rank (M := N) (φ.app Unit (x.step a) ⊓ φ.app Unit (y.step b))
  rw [← φ.app_identity,h]

theorem transfer (M : System) (U V : Option T → M.Sub Unit) (hu : U none = ⊤)
    (hv : V none = ⊤) (hh : SameTests M U V) :
    ∃ φ : (M.gen (Set.range U)).toSubmoduleSystem.Hom M.toSubmoduleSystem,
      SubAppCondition (M := M.gen (Set.range U)) (N := M) φ ∧
      ∀ (j : Option T) A, (into M (Set.range U)).app Unit A = U j → φ.app Unit A = V j := by
  let D := Set.range U
  let f := into M D
  have hf : SubAppCondition (M := M.gen D) (N := M) f := gen_in_proof_gen_closure
  have hm (j) : ∃ A, f.app Unit A = U j := by
    have h₀ : U j ∈ M.genClosure D Unit := a_membership_gen_closure (.gen (Set.mem_range_self _))
    rw [← range_identity_gen_closure] at h₀
    exact h₀
  choose W hw using hm
  have hg : ∀ ι [Fintype ι], (M.gen D).genClosure (Set.range W) ι = Set.univ := by
    have he : Set.range W = (f.app Unit) ⁻¹' D := by
      ext z
      exact ⟨fun ⟨j,hj⟩ => ⟨j,(hw j).symm.trans (congrArg _ hj)⟩,
        fun ⟨j,hj⟩ => ⟨j,hf.injective_algebra_map ((hw j).trans hj)⟩⟩
    intro ι _
    rw [he]
    exact gen_eq_univ_gen_closure
  have hn : W none = ⊤ :=
    hf.injective_algebra_map ((hw none).trans (hu.trans f.app_eq_top.symm))
  obtain ⟨φ,hφ,hr⟩ := to_ring_hom_eq_algebra_map (M.gen D) M W V hn hv hg (by
    intro ι κ _ _ a t
    rw [← hf κ,hf.app_i_sup]
    simp only [Hom.app_column_image,hw]
    exact hh a t)
  refine ⟨φ,hr,fun j A ha => ?_⟩
  have he : A = W j := hf.injective_algebra_map (ha.trans (hw j).symm)
  rw [he,hφ]

theorem transfer_flags (M : System) (U V : Option T → M.Sub Unit) (hu : U none = ⊤)
    (hv : V none = ⊤) (hh : SameTests M U V) :
    ∃ f : (M.gen (Set.range U)).F → M.F,
      Isometry f ∧ f 0 = 0 ∧ (∀ (a : ℝ≥0) x, f (a • x) = a • f x) ∧
      (∀ x y, jointRankMeasure (f x) (f y) = jointRankMeasure x y) ∧
      ∀ x a j, (inclusion M (Set.range U) x).step a = U j → (f x).step a = V j := by
  obtain ⟨φ,h,hφ⟩ := transfer M U V hu hv hh
  exact ⟨_,isometry_cone φ (h Unit),cone_eq_zero _ _,map_filtration_smul _ _,
    rank_map φ h,fun x a j he => hφ j (x.step a) he⟩

end PathFactorization
