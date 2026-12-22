module

public import Borrowing.ShortIdentity
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section

/-! The first m moments are coordinates near every positive simple spectrum. -/
noncomputable section
namespace Borrowing
open Real Finset Filter Topology
variable {m : ℕ} {x u : Fin m → ℝ}

def momentMap (x : Fin m → ℝ) (j : Fin m) := ∑ i, atomMoment j (x i)

def momentSlope (j : ℕ) (x : ℝ) := (-log x)^j - j*(-log x)^(j-1)

theorem atom_strict (j : ℕ) {t : ℝ} (ht : 0 < t) :
    HasStrictDerivAt (atomMoment j) (momentSlope j t) t := by
  have h := (hasStrictDerivAt_id t).mul ((hasStrictDerivAt_log ht.ne').neg.pow j)
  convert h using 1
  · rfl
  simp only [momentSlope,Pi.pow_apply,Pi.neg_apply,one_mul,id_eq]
  field_simp
  ring

def momentJacobian (x : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi (fun j => ∑ i, momentSlope j (x i) •
    (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ))

theorem strict_momentMap (hx : ∀ i, 0 < x i) :
    HasStrictFDerivAt momentMap (momentJacobian x) x := by
  apply (hasStrictFDerivAt_pi (φ:=fun j : Fin m => fun t : Fin m → ℝ =>
    ∑ i, atomMoment j (t i))).mpr
  intro j
  apply HasStrictFDerivAt.fun_sum (A:=fun i : Fin m => fun t : Fin m → ℝ => atomMoment j (t i))
  intro i _
  have ht : HasStrictFDerivAt (fun f : Fin m → ℝ => f i)
      (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ) x := hasStrictFDerivAt_apply i x
  exact (atom_strict j (hx i)).comp_hasStrictFDerivAt x (f:=fun f : Fin m → ℝ => f i) ht

theorem jacobian_apply (x u : Fin m → ℝ) (j : Fin m) :
    momentJacobian x u j = ∑ i, momentSlope j (x i)*u i := by
  simp [momentJacobian]

theorem jacobian_powers (h : momentJacobian x u = 0) (j : ℕ) (hj : j < m) :
    ∑ i, u i * (-log (x i))^j = 0 := by
  have he (l : ℕ) (hl : l < m) : ∑ i, u i * (-log (x i))^l =
      l * (∑ i, u i * (-log (x i))^(l-1)) := by
    have hh := congrFun h ⟨l,hl⟩
    rw [jacobian_apply,Pi.zero_apply] at hh
    simp only [momentSlope,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum] at hh
    simp_rw [mul_comm (u _)]
    exact sub_eq_zero.mp hh
  induction j with
  | zero => rw [he 0 hj,Nat.cast_zero,zero_mul]
  | succ j ih => rw [he _ hj,Nat.add_sub_cancel,ih (by omega),mul_zero]

theorem vandermonde_kernel (z : Fin m → ℝ) (hz : Function.Injective z)
    (h : ∀ j < m, ∑ i, u i*z i^j = 0) : u = 0 := by
  let s := univ.image z
  have hs : s.card ≤ m := by simpa using (card_image_le (s:=univ) (f:=z))
  funext l
  have he := finite_interpolation s u (fun _ => 0) z z (fun t => if t = z l then 1 else 0)
    (fun i _ => mem_image.mpr ⟨i,mem_univ _,rfl⟩) (by simp)
    (fun j hj => by rw [h j (hj.trans_le hs)]; simp)
  simpa [hz.eq_iff] using he

theorem moment_local (hx : ∀ i, 0 < x i) (hi : Function.Injective x) :
    map momentMap (𝓝 x) = 𝓝 (momentMap x) := by
  apply (strict_momentMap hx).map_nhds_eq_of_surj
  apply LinearMap.range_eq_top.mpr
  apply LinearMap.surjective_of_injective
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  apply vandermonde_kernel (fun i => -log (x i)) _ (jacobian_powers hu)
  intro i j hij
  exact hi (log_injOn_pos (hx i) (hx j) (neg_injective hij))

end Borrowing
