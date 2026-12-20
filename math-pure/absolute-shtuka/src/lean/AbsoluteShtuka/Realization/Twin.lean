module

public import ArithmeticFoundation.MetricUltralimits.QuotientAndGradedSystems.SubBot
public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.SubSubmoduleSystem

@[expose] public section


/-! A normalized product internal to the original measured linear structures. -/
noncomputable section
namespace AbsoluteShtuka.Ranks
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.FiniteMassSubmoduleSystem (rank SubAppCondition)
open scoped NNReal
variable {K : Type} [Field K] (M : FiniteMassSubmoduleSystem.{0} K)
variable {ι : Type} [Fintype ι]

abbrev pairSpace := FiniteMassSubmoduleSystem.productSubmodules (fun _ : Bool => M)
abbrev twin := (pairSpace M).tendstoDistinct (1/2) (by norm_num)

def incl : M.toSubmoduleSystem.Hom (twin M).toSubmoduleSystem :=
  Hom.productHom (N := fun _ : Bool => M.toSubmoduleSystem) (fun _ => Hom.idImpl _)

def proj (b : Bool) : (twin M).toSubmoduleSystem.Hom M.toSubmoduleSystem :=
  (exists_component_hom (N := fun _ : Bool => M.toSubmoduleSystem) b).choose

def liftPair (f : Bool → Bool) (g : M.toSubmoduleSystem.Hom M.toSubmoduleSystem) :
    (twin M).toSubmoduleSystem.Hom (twin M).toSubmoduleSystem :=
  Hom.productHom (N := fun _ : Bool => M.toSubmoduleSystem) (fun b => g.comp (proj M (f b)))

theorem component (b : Bool) (x : (twin M).Sub ι) :
    (proj M b).app ι x = productComponent (N := fun _ : Bool => M.toSubmoduleSystem) x b := by
  have h := (exists_component_hom (N := fun _ : Bool => M.toSubmoduleSystem) b).choose_spec ι
    (productComponent (N := fun _ : Bool => M.toSubmoduleSystem) x)
  rw [product_submodules_components (N := fun _ : Bool => M.toSubmoduleSystem) x] at h
  exact h

theorem comp_ext {x y : (twin M).Sub ι}
    (h : ∀ b, (proj M b).app ι x = (proj M b).app ι y) : x = y := by
  simp only [component] at h
  exact (MapRelIffMapInfTheory.productOrderIso (fun _ : Bool => M.toSubmoduleSystem) ι).symm.injective (funext h)

@[simp] theorem incl_proj (b : Bool) (x : M.Sub ι) :
    (proj M b).app ι ((incl M).app ι x) = x :=
  (exists_component_hom (N := fun _ : Bool => M.toSubmoduleSystem) b).choose_spec ι (fun _ => x)

@[simp] theorem pair_proj (f : Bool → Bool) (g : M.toSubmoduleSystem.Hom M.toSubmoduleSystem)
    (b : Bool) (x : (twin M).Sub ι) :
    (proj M b).app ι ((liftPair M f g).app ι x) = g.app ι ((proj M (f b)).app ι x) :=
  (exists_component_hom (N := fun _ : Bool => M.toSubmoduleSystem) b).choose_spec ι
    (fun j => g.app ι ((proj M (f j)).app ι x))

theorem mean (x : (twin M).Sub ι) :
    rank (M := twin M) x =
      (rank (M := M) ((proj M true).app ι x) + rank (M := M) ((proj M false).app ι x)) / 2 := by
  rw [FiniteMassSubmoduleSystem.tendsto_distinct_enn_real (pairSpace M) (1/2) (by norm_num) x, AppSubTheory.rank_eq_sum_components (P := fun _ : Bool => M) x,
    Fintype.sum_bool, component, component]
  norm_num
  ring

theorem incl_dim : SubAppCondition (M := M) (N := twin M) (incl M) := by
  intro κ _ x
  rw [mean, incl_proj, incl_proj]
  ring

def swap := liftPair M Bool.not (Hom.idImpl _)

theorem swap_dim : SubAppCondition (M := twin M) (N := twin M) (swap M) := by
  intro κ _ x
  simp only [mean, swap, pair_proj, Bool.not_true, Bool.not_false, Hom.app_eq_a, add_comm]

theorem swap_twice (x : (twin M).Sub ι) : (swap M).app ι ((swap M).app ι x) = x := by
  apply comp_ext M
  intro b
  simp only [swap, pair_proj, Bool.not_not, Hom.app_eq_a]

theorem swap_incl (x : M.Sub ι) : (swap M).app ι ((incl M).app ι x) = (incl M).app ι x := by
  apply comp_ext M
  intro b
  simp only [swap, pair_proj, incl_proj, Hom.app_eq_a]

theorem moved (hm : M.mass = 1) : ∃ x : (twin M).Sub Unit, (swap M).app Unit x ≠ x := by
  let s : Bool → M.Sub Unit := fun b => if b then ⊤ else ⊥
  let x : (twin M).Sub Unit := productSubmodulesSub (M := fun _ : Bool => M.toSubmoduleSystem) s
  have c (b : Bool) : (proj M b).app Unit x = s b :=
    (exists_component_hom (N := fun _ : Bool => M.toSubmoduleSystem) b).choose_spec Unit s
  refine ⟨x, fun e => ?_⟩
  have z := congrArg ((proj M true).app Unit) e
  rw [swap, pair_proj, Hom.app_eq_a, c, c] at z
  have botTop : (⊥ : M.Sub Unit) = ⊤ := z
  change rank (M := M) (⊤ : M.Sub Unit) = 1 at hm
  rw [← botTop, FiniteMassSubmoduleSystem.rank_bot] at hm
  exact zero_ne_one hm

variable {G : Type} [Group G] (a : SubmoduleSystem.Action G M.toSubmoduleSystem)

def diagonalAction : SubmoduleSystem.Action G (twin M).toSubmoduleSystem where
  hom g := liftPair M id (a.hom g)
  one κ _ x := by
    apply comp_ext M
    intro b
    rw [pair_proj, a.one]
    rfl
  mul g h κ _ x := by
    apply comp_ext M
    intro b
    rw [pair_proj, pair_proj, pair_proj, a.mul]
    rfl

theorem action_dim (h : ∀ g, SubAppCondition (M := M) (N := M) (a.hom g)) (g : G) :
    SubAppCondition (M := twin M) (N := twin M) ((diagonalAction M a).hom g) := by
  intro κ _ x
  simp only [mean, diagonalAction, pair_proj, h g κ, id_eq]

theorem action_incl (g : G) (x : M.Sub ι) :
    ((diagonalAction M a).hom g).app ι ((incl M).app ι x) = (incl M).app ι ((a.hom g).app ι x) := by
  apply comp_ext M
  intro b
  simp only [diagonalAction, pair_proj, incl_proj]

theorem action_swap (g : G) (x : (twin M).Sub ι) :
    ((diagonalAction M a).hom g).app ι ((swap M).app ι x) =
      (swap M).app ι (((diagonalAction M a).hom g).app ι x) := by
  apply comp_ext M
  intro b
  simp only [diagonalAction, swap, pair_proj, Hom.app_eq_a, id_eq]

#print axioms incl_dim
#print axioms swap_dim
#print axioms swap_incl
#print axioms swap_twice
#print axioms moved
#print axioms action_dim
#print axioms action_incl
#print axioms action_swap
end AbsoluteShtuka.Ranks
