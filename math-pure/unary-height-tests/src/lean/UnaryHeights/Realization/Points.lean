module

public import Mathlib.RingTheory.Coalgebra.GroupLike
public import Mathlib.RingTheory.Coalgebra.Basic

@[expose] public section

open scoped TensorProduct

noncomputable section
namespace IntegralRealization.Points
open Coalgebra Finsupp
variable (K : Type*) [CommRing K] {X Y Z : Type*}

def point (x : X) : X →₀ K := single x 1

theorem group_like (x : X) : IsGroupLikeElem K (point K x) := by
  constructor <;> simp [point]

def slice (x : X) :=
  (TensorProduct.lid K (X →₀ K)).toLinearMap.comp
    (TensorProduct.map (FunLike.evalLinearMap K (X →₀ K) x : (X →₀ K) →ₗ[K] K) (LinearMap.id (R := K) (M := X →₀ K)))

theorem contract (x : X) (v : X →₀ K) :
    slice K x (comul (R := K) v) = single x (v x) := by
  have h : (slice K x).comp (comul (R := K)) =
      (lsingle x).comp (FunLike.evalLinearMap K (X →₀ K) x : (X →₀ K) →ₗ[K] K) := by
    apply Finsupp.lhom_ext
    intro y b
    by_cases e : y = x
    · subst y
      simp [slice]
    · simp [slice, single_eq_of_ne (Ne.symm e)]
  exact LinearMap.congr_fun h v

def Connected : Prop := ∀ a : K, a * a = a → a = 0 ∨ a = 1

theorem domain [IsDomain K] : Connected K := by
  intro a e
  exact or_iff_not_imp_left.mpr fun ne => mul_left_cancel₀ ne (e.trans (mul_one a).symm)

theorem recognize [Nontrivial K] (hc : Connected K) (v : X →₀ K) :
    IsGroupLikeElem K v ↔ ∃! x, v = point K x := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ : ∃ x, v x ≠ 0 := by
      by_contra! hn
      exact h.ne_zero (Finsupp.ext hn)
    have he := contract K x v
    rw [h.comul_eq_tmul_self] at he
    have eq : v = point K x := by
      have c : v x • v = single x (v x) := by simpa [slice] using he
      have e : v x * v x = v x := by simpa using DFunLike.congr_fun c x
      have one := (hc _ e).resolve_left hx
      simpa [one,point] using c
    exact ⟨x,eq,fun y hy => single_left_injective one_ne_zero (hy.symm.trans eq)⟩
  · rintro ⟨x,rfl,-⟩
    exact group_like K x

def push (f : X → Y) : (X →₀ K) →ₗc[K] (Y →₀ K) where
  toLinearMap := lmapDomain K K f
  counit_comp := by apply Finsupp.lhom_ext; intros; simp
  map_comp_comul := by apply Finsupp.lhom_ext; intros; simp

theorem decode [Nontrivial K] (hc : Connected K) (L : (X →₀ K) →ₗc[K] (Y →₀ K)) : ∃! f : X → Y, L = push K f := by
  have h (x : X) := (recognize K hc _).mp ((group_like K x).map L)
  choose f hf using fun x => (h x).exists
  have eq : L.toLinearMap = (push K f).toLinearMap := by
    apply Finsupp.lhom_ext
    intro x b
    have e : L.toLinearMap (point K x) = point K (f x) := hf x
    rw [show single x b = b • point K x by simp [point,smul_single], map_smul, map_smul,e]
    simp [point,push]
  refine ⟨f,DFunLike.ext _ _ (fun v => LinearMap.congr_fun eq v),?_⟩
  intro g hg
  funext x
  apply (h x).unique _ (hf x)
  rw [hg]
  change lmapDomain K K g _ = _
  simp [point]

theorem functorial (f : X → Y) (g : Y → Z) :
    (push K g).comp (push K f) = push K (g ∘ f) := by
  apply DFunLike.ext
  intro v
  exact Finsupp.mapDomain_comp.symm

-- One diagonal on every free module, natural for all functions.
-- It suffices to impose naturality on maps from a singleton.
theorem forced_diagonal (D : ∀ I : Type, (I →₀ K) →ₗ[K] (I →₀ K) ⊗[K] (I →₀ K))
    (one : D Unit (point K ()) = point K () ⊗ₜ[K] point K ())
    (naturality : ∀ (I : Type) (f : Unit → I),
      (D I).comp (lmapDomain K K f) =
        (TensorProduct.map (lmapDomain K K f) (lmapDomain K K f)).comp (D Unit))
    (I : Type) : D I = comul (R := K) := by
  apply Finsupp.lhom_ext
  intro i a
  have h := LinearMap.congr_fun (naturality I (fun _ => i)) (point K ())
  simp only [LinearMap.comp_apply,one,TensorProduct.map_tmul] at h
  have e : D I (point K i) = point K i ⊗ₜ[K] point K i := by simpa [point] using h
  rw [show single i a = a • point K i by simp [point,smul_single],map_smul,map_smul,
    e,(group_like K i).comul_eq_tmul_self]

theorem forced_counit (E : ∀ I : Type, (I →₀ K) →ₗ[K] K)
    (one : E Unit (point K ()) = 1)
    (naturality : ∀ (I : Type) (f : Unit → I), (E I).comp (lmapDomain K K f) = E Unit)
    (I : Type) : E I = counit (R := K) := by
  apply Finsupp.lhom_ext
  intro i a
  have h := LinearMap.congr_fun (naturality I (fun _ => i)) (point K ())
  rw [one] at h
  have e : E I (point K i) = 1 := by simpa [point] using h
  rw [show single i a = a • point K i by simp [point,smul_single],map_smul,map_smul,
    e,(group_like K i).counit_eq_one]

end IntegralRealization.Points
