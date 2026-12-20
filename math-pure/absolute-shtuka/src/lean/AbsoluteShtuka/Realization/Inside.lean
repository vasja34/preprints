module

public import AbsoluteShtuka.Profiles.Depth
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Module.Rat
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

/-! The carrier spanned by the closed unary submodules of a local model.
The ambient module may have torsion. Only closed inputs are used for division. -/
noncomputable section
namespace AbsoluteShtuka.Inside
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.ClosedSubmoduleSystem AbsoluteShtuka.Profiles
open scoped nonZeroDivisors

variable (T : ClosedSubmoduleSystem) {i : Type} [Fintype i]

def visible : AddSubgroup T.W where
  carrier := {x | ∃ D ∈ T.C Unit, (fun _ : Unit => x) ∈ D.val}
  zero_mem' := ⟨⊥, T.bot_mem' _, Submodule.zero_mem _⟩
  add_mem' := by
    rintro x y ⟨D,d,h⟩ ⟨E,e,k⟩
    exact ⟨D ⊔ E, (T.C Unit).sup_mem d e,
      (D ⊔ E).val.add_mem ((le_sup_left : D ≤ D ⊔ E) h) ((le_sup_right : E ≤ D ⊔ E) k)⟩
  neg_mem' := by
    rintro x ⟨D,d,h⟩
    exact ⟨D,d,D.val.neg_mem h⟩

theorem least (V : AddSubgroup T.W)
    (h : ∀ D ∈ T.C Unit, ∀ x ∈ D.val, x () ∈ V) : visible T ≤ V := by
  rintro x ⟨D,d,hx⟩
  exact h D d _ hx

theorem supported {S : T.Sub i} (s : S ∈ T.C i) {x} (h : x ∈ S.val) (j : i) :
    x j ∈ visible T := by
  let t := selImpl ℤ fun _ : Unit => j
  refine ⟨S.map t,T.map_mem_C _ _ s,?_⟩
  have e : S ≤ (S.map t).comap t := Sub.comap_submodule_iff.mp le_rfl
  exact (Sub.comap_submodule_iff_order_on_submodules.mp (e h))

def traceOn (S : T.Sub i) : Set (i → visible T) := {x | (fun j => (x j).val) ∈ S.val}

theorem faithful {S Y : T.Sub i} (h : S ∈ T.C i) :
    traceOn T S ⊆ traceOn T Y ↔ S ≤ Y := by
  constructor
  · intro d x hx
    exact d (show (fun j => (⟨x j,supported T h hx j⟩ : visible T)) ∈ traceOn T S from hx)
  · exact fun d _ hx => d hx

theorem nonzero : Nontrivial (visible T) := by
  by_contra! h
  have b : T.o.pow Unit ≤ ⊥ := by
    intro x hx
    let y : visible T := ⟨x (),T.o.pow Unit,h_ss_identity_mem,hx⟩
    have z : y = 0 := Subsingleton.elim _ _
    change x = 0
    exact funext fun _ => congrArg Subtype.val z
  have u := gap T 1
  rw [Nat.cast_one, Nat.cast_one, T.rel_eq_zero_of_le (b.trans bot_le)] at u
  exact zero_ne_one u

variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes)

private theorem evaluate {R : Type} [CommRing R] (M : SubmoduleSystem.{0} R) (a : R)
    (v : Unit → M.W) (j : Unit) :
    arithmeticAction M.W (a • (1 : Matrix Unit Unit R)) v j = a • v j := by
  rw [act_identity, arithmetic_action_eq_eval]
  rfl

theorem division (a : ℤ) (ha : a ≠ 0) :
    Function.Bijective (fun x : visible (A.pl p).T => a • x) := by
  let V := (A.pl p).T
  constructor
  · intro x y e
    obtain ⟨D,d,h⟩ := (x-y).property
    let z : Unit → V.W := fun _ => (x-y).val
    have k : z ∈ ((⊥ : V.Sub Unit).comap (mult a)).val := by
      rw [Sub.submodule_system_iff_arithmetic_action]
      apply Sub.sub_iff_s_identity.mpr
      have m : a • (x-y) = 0 := by rw [smul_sub,show a • x = a • y from e,sub_self]
      funext j
      exact (evaluate V.toSubmoduleSystem a z j).trans
        ((int_smul_eq_zsmul V.mod a (z j)).trans (congrArg Subtype.val m))
    have m : z ∈ (D ⊓ (⊥ : V.Sub Unit).comap (mult a)).val := ⟨h,k⟩
    rw [mult,clean_scalar A p D d a ha] at m
    have hz : z = 0 := m
    exact sub_eq_zero.mp (Subtype.ext (congrFun hz ()))
  · intro x
    obtain ⟨D,d,h⟩ := x.property
    let s : ℝ := padicValInt p.val a
    have e : (V.scale (-s) D).map (mult a) = D := by
      rw [mult,A.map_smul_eq_scale_padicValInt p _ (V.scale_mem_C _ _ d) a ha]
      change V.scale s (V.scale (-s) D) = D
      rw [← single_eq_mul _ _ d,add_neg_cancel,s_identity d]
    rw [← e] at h
    obtain ⟨y,m,r⟩ := Sub.spec_iff_top.mp h
    exact ⟨⟨y (),_,V.scale_mem_C _ _ d,m⟩,Subtype.ext
      ((int_smul_eq_zsmul V.mod a (y ())).symm.trans
        ((evaluate V.toSubmoduleSystem a y ()).symm.trans (congrFun r ())))⟩

theorem rational :
    ∃! _m : Module ℚ (visible (A.pl p).T), True := by
  let U := visible (A.pl p).T
  have : IsLocalizedModule ℤ⁰ (LinearMap.id : U →ₗ[ℤ] U) := {
    map_units := fun s => (Module.End.isUnit_iff _).mpr
      (division A p s.val (mem_nonZeroDivisors_iff_ne_zero.mp s.2))
    surj := fun y => ⟨(y,1),one_smul _ _⟩
    exists_of_eq := fun e => ⟨1,congrArg (fun a : U => (1 : ℤ⁰) • a) e⟩ }
  exact ⟨IsLocalizedModule.module ℤ⁰ (LinearMap.id : U →ₗ[ℤ] U),
    trivial,fun _ _ => Subsingleton.elim _ _⟩

/-- A full scalar kernel leaves no nonzero trace on the intrinsic carrier. -/
theorem trace_kernel (a : ℤ) (ha : a ≠ 0) :
    let V := (A.pl p).T
    traceOn V ((⊥ : V.Sub Unit).comap (mult a)) = traceOn V (⊥ : V.Sub Unit) := by
  let V := (A.pl p).T
  refine Set.Subset.antisymm ?_ ?_
  swap
  · intro z h
    exact (bot_le : (⊥ : V.Sub Unit) ≤ (⊥ : V.Sub Unit).comap (mult a)) h
  intro z h
  obtain ⟨D,d,m⟩ := (z ()).property
  have k : (fun j => (z j).val) ∈ (D ⊓ (⊥ : V.Sub Unit).comap (mult a)).val := ⟨m,h⟩
  rw [mult,clean_scalar A p D d a ha] at k
  exact k

/-- The full image contains the whole intrinsic carrier. -/
theorem trace_image (a : ℤ) (ha : a ≠ 0) :
    let V := (A.pl p).T
    traceOn V ((⊤ : V.Sub Unit).map (mult a)) = traceOn V (⊤ : V.Sub Unit) := by
  let V := (A.pl p).T
  refine Set.Subset.antisymm ?_ ?_
  · intro z h
    exact (le_top : (⊤ : V.Sub Unit).map (mult a) ≤ (⊤ : V.Sub Unit)) h
  intro z _
  obtain ⟨y,hy⟩ := (division A p a ha).surjective (z ())
  change (fun j => (z j).val) ∈ ((⊤ : V.Sub Unit).map (mult a)).val
  apply Sub.spec_iff_top.mpr
  refine ⟨fun _ => y.val, ?_, ?_⟩
  · trivial
  · funext j
    exact (evaluate V.toSubmoduleSystem a (fun _ => y.val) j).trans
      ((int_smul_eq_zsmul V.mod a y.val).trans (congrArg Subtype.val hy))

#print axioms trace_kernel
#print axioms trace_image

#print axioms least
#print axioms supported
#print axioms faithful
#print axioms nonzero
#print axioms division
#print axioms rational
end AbsoluteShtuka.Inside
