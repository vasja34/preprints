module

public import SmithLayers.ImageFrame

@[expose] public section

noncomputable section
namespace SmithLayers.Local

open ArithmeticProofFramework IsLocalRing SmithLayers.Integral SmithLayers.Measure
open scoped Pointwise
variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
 (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
 (p : Nat.Primes) (u : Irreducible (p.val : R))

theorem prime_part (a : ℤ) (nz : a ≠ 0) :
    ∃ t : ℤ, a = (p.val : ℤ)^padicValInt p.val a * t ∧ IsCoprime (p.val : ℤ) t := by
  have h : (p.val : ℤ)^padicValInt p.val a ∣ a := by
    rw [← Nat.cast_pow, Int.natCast_dvd]
    exact pow_multiplicity_dvd _ _
  obtain ⟨t,e⟩ := h
  refine ⟨t,e,?_⟩
  have hp : Prime (p.val : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using p.property)
  rw [hp.coprime_iff_not_dvd]
  rintro ⟨y,b⟩
  have w : (p.val : ℤ)^(padicValInt p.val a+1) ∣ a := by
    refine ⟨y,?_⟩
    rw [pow_succ,mul_assoc,← b]
    exact e
  rw [← Nat.cast_pow,Int.natCast_dvd,Nat.pow_dvd_iff_le_multiplicity p.property.ne_one
    (Int.natAbs_ne_zero.mpr nz)] at w
  exact Nat.not_succ_le_self _ w

include u in
theorem ideal_value (a : ℤ) (nz : a ≠ 0) :
    Ideal.span {(a : R)} = maximalIdeal R ^ padicValInt p.val a := by
  obtain ⟨t,b,c⟩ := prime_part p a nz
  have e : IsCoprime (p.val : R) (t : R) := by simpa using c.map (Int.castRingHom R)
  obtain ⟨r,s,z⟩ := e
  have k := isUnit_or_isUnit_of_isUnit_add (show IsUnit (r * (p.val : R) + s * (t : R)) by
    rw [z];exact isUnit_one)
  have d := isUnit_of_mul_isUnit_right (k.resolve_left fun a =>
    u.not_isUnit (isUnit_of_mul_isUnit_right a))
  have j : (a : R) = (p.val : R)^padicValInt p.val a * (t : R) := by
    simpa only [Int.cast_mul,Int.cast_pow,Int.cast_natCast] using congrArg (Int.cast (R:=R)) b
  rw [j,Ideal.span_singleton_mul_right_unit d,u.maximalIdeal_eq,Ideal.span_singleton_pow]

def powers (R : Type) [CommRing R] [IsLocalRing R] (e : B → ℕ) : Submodule R (B → R) :=
  Submodule.pi Set.univ (fun i => (maximalIdeal R)^(e i))

omit [Fintype B] [IsDomain R] [IsDiscreteValuationRing R] in
theorem product_join {S : Type} [CommRing S] [IsLocalRing S] (e f : B → ℕ) :
    powers S e ⊔ powers S f = powers S (fun i => min (e i) (f i)) := by
  have h (i : B) :
      (maximalIdeal S)^e i ⊔ (maximalIdeal S)^f i = (maximalIdeal S)^(min (e i) (f i)) := by
    rcases le_total (e i) (f i) with a|a
    · rw [min_eq_left a,sup_eq_left.mpr (Ideal.pow_le_pow_right a)]
    rw [min_eq_right a,sup_eq_right.mpr (Ideal.pow_le_pow_right a)]
  ext x
  simp only [powers,Submodule.mem_sup, Submodule.mem_pi,Set.mem_univ,forall_true_left,← h]
  constructor
  · rintro ⟨y,t,z,b,rfl⟩ i
    exact ⟨_,t i,_,b i,rfl⟩
  intro d
  choose y a z b c using d
  exact ⟨y,a,z,b,funext c⟩

theorem lengths (e : B → ℕ) : rel (⊤ : Submodule R (B → R)) (powers R e) = ↑(∑ i, e i) := by
  let I := fun i => (maximalIdeal R)^(e i)
  let f := LinearMap.piMap (fun i => (I i).mkQ)
  have onto : Function.Surjective f := by
    intro y
    choose x a using fun i => (I i).mkQ_surjective (y i)
    exact ⟨x,funext a⟩
  have a : LinearMap.ker f = powers R e := by
    ext x
    rw [LinearMap.mem_ker, powers,Submodule.mem_pi]
    change (fun i => (I i).mkQ (x i)) = 0 ↔ _
    simp only [funext_iff,Pi.zero_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,
      Set.mem_univ,forall_true_left,I]
  rw [← a,ker_test,Submodule.map_top,LinearMap.range_eq_top.mpr onto,Module.length_top,
    Module.length_pi_of_fintype,Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => IsDiscreteValuationRing.length_quotient_pow_maximalIdeal R _

include u

omit [Fintype B] in
theorem floors (n : ℕ) :
    (level (p.val:R) n : Submodule R (B → R)) = powers R (fun _ => n) := by
  ext x
  rw [level,Submodule.mem_smul_pointwise_iff_exists,powers,Submodule.mem_pi]
  simp only [Submodule.mem_top,true_and,Set.mem_univ,forall_true_left,u.maximalIdeal_eq,
    Ideal.span_singleton_pow,Ideal.mem_span_singleton,funext_iff,Pi.smul_apply,smul_eq_mul]
  constructor
  · rintro ⟨y,t⟩ i
    exact ⟨y i,(t i).symm⟩
  intro a
  choose y t using a
  exact ⟨y,fun i => (t i).symm⟩

theorem positions_value [DecidableEq B] (q : B → ℤ) :
    span R (select q) = powers R (fun i : Active q => padicValInt p.val (q i.val)) := by
  ext x
  have m : x ∈ powers R (fun i : Active q => padicValInt p.val (q i.val)) ↔
      ∀ i : Active q, (q i.val : R) ∣ x i := by
    simp only [powers,Submodule.mem_pi,Set.mem_univ,forall_true_left]
    exact forall_congr' fun i => by rw [← ideal_value R p u _ i.property,Ideal.mem_span_singleton]
  rw [m]
  constructor
  · rintro ⟨y,rfl⟩ i
    exact ⟨y i,by rw [mv,select,cast_diag,Matrix.mulVec_diagonal]⟩
  intro a
  choose y e using a
  refine ⟨y,?_⟩
  funext i
  rw [mv,select,cast_diag,Matrix.mulVec_diagonal]
  exact (e i).symm

variable [CharZero R] [DecidableEq I] [DecidableEq B] {A : Matrix J I ℤ} {q : B → ℤ}

omit u [DecidableEq B] in
theorem positive_sum (q : B → ℤ) (f : ℤ → ℕ) (h : f 0 = 0) :
    (∑ i : Active q, f (q i.val)) = ∑ i, f (q i) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => q i ≠ 0)]
  have c (i : {i // ¬ q i ≠ 0}) : q i.val = 0 := not_not.mp i.property
  simp only [c,h, Finset.sum_const_zero,add_zero]

theorem local_length (s : Smith A q) :
    rel (sp R (span ℚ A)) (span R A) = ↑(∑ i, padicValInt p.val (q i)) := by
  rw [local_smith R s,positions_value R p u,lengths,positive_sum q (padicValInt p.val) padicValInt.zero]

theorem local_depth (s : Smith A q) (n : ℕ) :
    rel (sp R (span ℚ A)) (span R A ⊔ level (p.val : R) n) =
      ↑(∑ i, min n (padicValInt p.val (q i))) := by
  rw [local_truncated R s,positions_value R p u,floors R p u,product_join,lengths,
    positive_sum q (fun z => min (padicValInt p.val z) n) (by simp)]
  simp only [min_comm n]


end SmithLayers.Local
