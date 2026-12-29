module

public import FlagResolution.Queries
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.RingDivision

/-! # Dimensions of the joint vanishing spaces at zero, one and infinity -/

@[expose] public section
noncomputable section
namespace FlagResolution.Poly
open Polynomial Module
variable {K : Type} [Field K]

instance finiteSpace (d : ℕ) : FiniteDimensional K (degreeLT K d) :=
  (degreeLTEquiv K d).symm.finiteDimensional

theorem size (K : Type) [Field K] (d : ℕ) :
    finrank K (degreeLT K d) = d := by
  rw [(degreeLTEquiv K d).finrank_eq,finrank_pi,Fintype.card_fin]

/-- Vanishing along a finite divisor and a degree constraint at infinity. -/
def space (d : ℕ) (P : K[X]) (n : ℕ) : Submodule K (degreeLT K d) where
  carrier := {f | P ∣ f.val ∧ f.val ∈ degreeLT K n}
  zero_mem' := ⟨dvd_zero _,(degreeLT K n).zero_mem⟩
  add_mem' := fun hf hg => ⟨dvd_add hf.1 hg.1,(degreeLT K n).add_mem hf.2 hg.2⟩
  smul_mem' := fun a _ hf =>
    ⟨by rw [Submodule.coe_smul_of_tower,smul_eq_C_mul]; exact dvd_mul_of_dvd_right hf.1 _,
      (degreeLT K n).smul_mem a hf.2⟩

theorem mem_space {d n : ℕ} {P : K[X]} {f : degreeLT K d} :
    f ∈ space d P n ↔ P ∣ f.val ∧ f.val ∈ degreeLT K n := Iff.rfl

def mult (P : K[X]) (n : ℕ) : degreeLT K (n-P.natDegree) →ₗ[K] K[X] :=
  (LinearMap.mulLeft K P).comp (degreeLT K (n-P.natDegree)).subtype

theorem mult_inj {P : K[X]} (hp : P ≠ 0) (n : ℕ) :
    Function.Injective (mult P n) := by
  intro f g e
  exact Subtype.ext (mul_left_cancel₀ hp (show P * f.val = P * g.val from e))

theorem product_mem {P f : K[X]} (hp : P ≠ 0) (n : ℕ) :
    P * f ∈ degreeLT K n ↔ f ∈ degreeLT K (n-P.natDegree) := by
  by_cases h : f = 0
  · subst f
    simp
  rw [mem_degreeLT,mem_degreeLT,← natDegree_lt_iff_degree_lt (mul_ne_zero hp h),
    ← natDegree_lt_iff_degree_lt h,natDegree_mul hp h]
  omega

theorem space_range {d n : ℕ} (hn : n ≤ d) {P : K[X]} (hp : P ≠ 0) :
    (space d P n).map (degreeLT K d).subtype = LinearMap.range (mult P n) := by
  ext f
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨⟨u,e⟩,hu⟩ := mem_space.mp hg
    rw [e] at hu
    exact ⟨⟨u,(product_mem hp n).mp hu⟩,e.symm⟩
  · rintro ⟨u,rfl⟩
    have h := (product_mem hp n).mpr u.property
    exact ⟨⟨P * u.val, degreeLT_mono hn h⟩,⟨dvd_mul_right _ _,h⟩,rfl⟩

theorem space_size {d n : ℕ} (hn : n ≤ d) {P : K[X]} (hp : P ≠ 0) :
    finrank K (space d P n) = n - P.natDegree := by
  rw [← Submodule.finrank_map_subtype_eq,space_range hn hp,
    LinearMap.finrank_range_of_inj (mult_inj hp _),size]

def aCut (K : Type) [Field K] (d i : ℕ) := space d ((X:K[X]) ^ i) d
def bCut (K : Type) [Field K] (d i : ℕ) := space d ((X - 1:K[X]) ^ i) d
def cCut (K : Type) [Field K] (d i : ℕ) := space d (1:K[X]) (d-i)

theorem powers (K : Type) [Field K] (i j : ℕ) :
    IsCoprime ((X:K[X])^i) ((X-1)^j) := by
  have h : IsUnit ((0:K)-1) := (by simp : (0:K)-1 ≠ 0).isUnit
  simpa using (isCoprime_X_sub_C_of_isUnit_sub h).pow (m := i) (n := j)

theorem intersection (K : Type) [Field K] (d k i j : ℕ) :
    cCut K d k ⊓ (aCut K d i ⊓ bCut K d j) =
      space d ((X:K[X])^i * (X-1)^j) (d-k) := by
  ext f
  simp only [cCut,aCut,bCut,Submodule.mem_inf,mem_space,one_dvd, true_and,f.property,and_true]
  exact ⟨fun h => ⟨(powers K i j).mul_dvd h.2.1 h.2.2,h.1⟩,fun h =>
    ⟨h.2,(dvd_mul_right _ _).trans h.1,(dvd_mul_left _ _).trans h.1⟩⟩

theorem joint_size (K : Type) [Field K] (d k i j : ℕ) :
    finrank K (cCut K d k ⊓ (aCut K d i ⊓ bCut K d j) : Submodule K _) =
      d - (k+i+j) := by
  have y : (X-1:K[X]) ≠ 0 := by simpa using (X_sub_C_ne_zero (1:K))
  have l := pow_ne_zero i (X_ne_zero (R := K))
  have r := pow_ne_zero j y
  rw [intersection,space_size (Nat.sub_le _ _) (mul_ne_zero l r),natDegree_mul l r,
    natDegree_pow,natDegree_pow,natDegree_X]
  have t : (X-1:K[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1:K)
  rw [t,mul_one,mul_one]
  omega

end FlagResolution.Poly
