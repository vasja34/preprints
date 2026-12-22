module

public import CubicLifts.Octic
public import Mathlib.Tactic.ComputeDegree

/-! The two test polynomials have simple roots over an algebraic closure.
For the octic the root is chosen away from zero, even when a vanishes. -/

@[expose] public section
namespace CubicLifts

open Polynomial
variable {K : Type} [Field K] {c : K × K}

noncomputable def graphPoly (c : K × K) : K[X] := X^3 + C c.1 * X + C c.2
noncomputable def gradientPoly (c : K × K) : K[X] := C 3*X^2 + C c.1
noncomputable def octicPoly (c : K × K) : K[X] :=
  C (-(4*c.1^3 + 27*c.2^2)) *
    (X^8+C (18*c.1)*X^4+C (108*c.2)*X^2-C (27*c.1^2))

@[simp] theorem graph_eval (c : K × K) (x : K) : (graphPoly c).eval x = graph c x := by
  simp [graph, graphPoly]

@[simp] theorem gradient_eval (c : K × K) (x : K) :
    (gradientPoly c).eval x = gradient c x := by
  simp [gradient, gradientPoly]

@[simp] theorem octic_eval (c : K × K) (m : K) : (octicPoly c).eval m = octic c m := by
  simp [octic, octicPoly]

theorem graph_degree (c : K × K) : (graphPoly c).natDegree = 3 := by
  unfold graphPoly
  compute_degree!

theorem gradient_degree (h₃ : (3:K) ≠ 0) (c : K × K) :
    (gradientPoly c).natDegree = 2 := by
  unfold gradientPoly
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul h₃, natDegree_X_pow]
  rw [natDegree_C_mul h₃, natDegree_X_pow, natDegree_C]; decide

theorem octic_degree (hs : smooth c) : (octicPoly c).natDegree = 8 := by
  rw [octicPoly, natDegree_C_mul (neg_ne_zero.mpr hs)]
  compute_degree!

theorem root_at_one {P : K[X]} (hp : P ≠ 0) {r : K} (he : P.eval r = 0)
    (hd : P.derivative.eval r ≠ 0) : rootMultiplicity r P = 1 := by
  have h := (rootMultiplicity_pos hp).mpr he
  have h' : ¬ 1 < rootMultiplicity r P :=
    fun hh => hd ((one_lt_rootMultiplicity_iff_isRoot hp).mp hh).2
  omega

theorem graph_simple [IsAlgClosed K] (hs : smooth c) :
    ∃ r, rootMultiplicity r (graphPoly c) = 1 := by
  have h := graph_degree c
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (graphPoly c)
    (degree_ne_of_natDegree_ne (show (graphPoly c).natDegree ≠ 0 by omega))
  have he : cubic c (r,0) = 0 := by
    simpa [IsRoot,graph,cubic] using hr
  refine ⟨r, root_at_one (by intro e; simp [e] at h) hr ?_⟩
  have hh := no_singularity hs he rfl
  simpa [graphPoly, derivative_mul, show (2:K)+1 = 3 by ring] using hh

theorem octic_nonzero_root [IsAlgClosed K] (h₂ : (2:K) ≠ 0) (h₃ : (3:K) ≠ 0) (hs : smooth c) :
    ∃ m, m ≠ 0 ∧ octic c m = 0 := by
  have h27 : (27:K) ≠ 0 := by rw [show (27:K) = 3^3 by ring]; exact pow_ne_zero _ h₃
  by_cases ha : c.1 = 0
  · have hb : c.2 ≠ 0 := by intro e; apply hs; rw [ha,e]; ring
    have h108 : (108:K) ≠ 0 := by
      rw [show (108:K) = 2^2*27 by ring]
      exact mul_ne_zero (pow_ne_zero _ h₂) h27
    obtain ⟨m,hm⟩ := IsAlgClosed.exists_pow_nat_eq (-(108*c.2)) (by decide : 0 < (6:ℕ))
    have hn : m ≠ 0 := by
      rintro rfl
      exact neg_ne_zero.mpr (mul_ne_zero h108 hb) (by simpa using hm.symm)
    refine ⟨m,hn,?_⟩
    rw [octic,ha,show m^8 = m^6*m^2 by ring,hm]
    ring
  · have h := octic_degree hs
    obtain ⟨m,hm⟩ := IsAlgClosed.exists_root (octicPoly c)
      (degree_ne_of_natDegree_ne (show (octicPoly c).natDegree ≠ 0 by omega))
    rw [IsRoot, octic_eval] at hm
    refine ⟨m,?_,hm⟩
    rintro rfl
    apply mul_ne_zero (neg_ne_zero.mpr hs) (neg_ne_zero.mpr (mul_ne_zero h27 (pow_ne_zero 2 ha)))
    simpa only [octic,zero_pow (by decide : (8:ℕ) ≠ 0),zero_pow (by decide : (4:ℕ) ≠ 0),
      zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero,zero_sub] using hm

theorem octic_simple [IsAlgClosed K] (h₂ : (2:K) ≠ 0) (h₃ : (3:K) ≠ 0) (hs : smooth c) :
    ∃ r, rootMultiplicity r (octicPoly c) = 1 := by
  obtain ⟨m,hm,he⟩ := octic_nonzero_root h₂ h₃ hs
  have h := octic_degree hs
  refine ⟨m, root_at_one (by intro e; simp [e] at h) (by rw [octic_eval]; exact he) ?_⟩
  intro hd
  have hd' : -(4*c.1^3+27*c.2^2)*(8*m^7+72*c.1*m^3+216*c.2*m) = 0 := by
    simp only [octicPoly, derivative_mul, derivative_X_pow, derivative_C, map_add, map_sub,
      zero_mul,zero_add,eval_mul,eval_C,eval_pow,eval_X,eval_add,eval_sub,eval_zero] at hd
    norm_num only at hd
    linear_combination hd
  have e := (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr hs)
  have ee := (mul_eq_zero.mp hd').resolve_left (neg_ne_zero.mpr hs)
  have u : m^6+9*c.1*m^2+27*c.2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 h₂) hm)
    linear_combination ee
  have v : m^4+3*c.1 = 0 := by
    apply sq_eq_zero_iff.mp
    apply mul_left_cancel₀ h₃
    linear_combination 4*m^2*u - e
  have w : 27*c.2 = 2*m^6 := by linear_combination u - 3*m^2*v
  apply hs
  have ha : 3*c.1 = -m^4 := by linear_combination v
  apply mul_left_cancel₀ (pow_ne_zero 3 h₃)
  rw [mul_zero,show (3:K)^3*(4*c.1^3 + 27*c.2^2) = 4*(3*c.1)^3+(27*c.2)^2 by ring,
    ha,w]
  ring

end CubicLifts
