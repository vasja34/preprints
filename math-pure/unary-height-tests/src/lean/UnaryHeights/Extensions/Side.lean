module

public import UnaryHeights.Extensions.Scalar

@[expose] public section

noncomputable section
namespace LocalExtensions
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore
open scoped ENNReal NNReal
set_option maxHeartbeats 1400000
namespace Side
variable (M K : MeasuredSubmoduleSystem.{0} ℤ) (c : ℝ≥0) {i k : Type} [Fintype i] [Fintype k]

def pieces : Bool → SubmoduleSystem.{0} ℤ
  | false => M.toSubmoduleSystem
  | true => K.toSubmoduleSystem

abbrev P := SubmoduleSystem.productSubmodules (pieces M K)
abbrev π₀ : Hom (P M K) M.toSubmoduleSystem := (exists_component_hom (N:=pieces M K) false).choose
abbrev π₁ : Hom (P M K) K.toSubmoduleSystem := (exists_component_hom (N:=pieces M K) true).choose

def put (X : M.Sub i) : (P M K).Sub i :=
  productSubmodulesSub (M:=pieces M K) (fun | false => X | true => (⊥ : K.Sub i))

@[simp] theorem fst (X : M.Sub i) : (π₀ M K).app i (put M K X) = X :=
  (exists_component_hom (N:=pieces M K) false).choose_spec i (fun | false => X | true => (⊥ : K.Sub i))

@[simp] theorem snd (X : M.Sub i) : (π₁ M K).app i (put M K X) = ⊥ :=
  (exists_component_hom (N:=pieces M K) true).choose_spec i (fun | false => X | true => (⊥ : K.Sub i))

theorem ext {X Y : (P M K).Sub i} (h : (π₀ M K).app i X = (π₀ M K).app i Y)
    (e : (π₁ M K).app i X = (π₁ M K).app i Y) : X = Y := by
  obtain ⟨U,rfl⟩ := bijective_sub.2 X
  obtain ⟨V,rfl⟩ := bijective_sub.2 Y
  refine congrArg (productSubmodulesSub (M:=pieces M K)) (funext fun b => ?_)
  cases b
  · exact ((exists_component_hom (N:=pieces M K) false).choose_spec i U).symm.trans
      (h.trans ((exists_component_hom (N:=pieces M K) false).choose_spec i V))
  · exact ((exists_component_hom (N:=pieces M K) true).choose_spec i U).symm.trans
      (e.trans ((exists_component_hom (N:=pieces M K) true).choose_spec i V))

def δ (X Y : (P M K).Sub i) :=
  M.rel ((π₀ M K).app i X) ((π₀ M K).app i Y) +
  c * K.rel ((π₁ M K).app i X) ((π₁ M K).app i Y)

theorem laws : SubmoduleSystemRelSubRelMapDataMeasuredSubmoduleSystem (P M K) (δ M K c) where
  rel_eq_zero h := by
    unfold δ
    rw [M.rel_eq_zero_of_le ((π₀ M K).mono h),K.rel_eq_zero_of_le ((π₁ M K).mono h),mul_zero,add_zero]
  hRelIdentity X Y := by
    unfold δ
    rw [map_inf,map_inf,M.rel_inf,K.rel_inf]
  rel_add h e := by
    unfold δ
    rw [M.rel_add ((π₀ M K).mono h) ((π₀ M K).mono e),
      K.rel_add ((π₁ M K).mono h) ((π₁ M K).mono e),mul_add,add_add_add_comm]
  rel_map t X Y := by
    simp only [δ,map_sup,Hom.app_map,Hom.app_comap,M.rel_map,K.rel_map]

def sum := MeasuredSubmoduleSystem.subringLinearMap (P M K) (δ M K c) (laws M K c)

theorem keep (X Y : M.Sub i) : (sum M K c).rel (put M K X) (put M K Y) = M.rel X Y := by
  change δ M K c _ _ = _
  rw [δ,fst,fst,snd,snd,K.rel_eq_zero_of_le le_rfl,mul_zero,add_zero]

theorem zero : put M K (⊥ : M.Sub i) = ⊥ := by
  apply ext <;> simp

theorem plus (X Y : M.Sub i) : put M K (X ⊔ Y) = put M K X ⊔ put M K Y := by
  apply ext <;> simp

theorem image (t : Matrix k i ℤ) (X : M.Sub i) : put M K (X.map t) = (put M K X).map t := by
  apply ext <;> simp [Hom.app_map]

theorem pull (t : Matrix k i ℤ) (X : M.Sub i) (Y : M.Sub k) :
    put M K (X ⊓ Y.comap t) = put M K X ⊓ (put M K Y).comap t := by
  apply ext <;> simp [Hom.app_comap]

end Side
end LocalExtensions
