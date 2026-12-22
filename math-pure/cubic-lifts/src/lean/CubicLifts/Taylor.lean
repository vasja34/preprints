module

public import CubicLifts.Squares
public import Mathlib.Algebra.Polynomial.Taylor

/-! One-variable tools for the rank appendix. All divisions take place
in the residue field or by certified units. -/

@[expose] public section
namespace CubicLifts.Family
open Finset Polynomial
variable {R K : Type} [CommRing R] [Field K] {ρ : R →+* K}

theorem at_residue (ρ : R →+* K) (f : R[X]) {x : R} {a : K} (hx : ρ x = a) :
    ρ (f.eval x) = (f.map ρ).eval a := by rw [← hx,eval_map,eval₂_at_apply]

theorem difference (f : R[X]) {x y : R} {a : K} (hx : ρ x = a) (hy : ρ y = a) :
    ∃ b, f.eval x - f.eval y = b*(x-y) ∧ ρ b = (derivative (f.map ρ)).eval a := by
  obtain ⟨c,h⟩ := exists_mul_sq_add_linear_part_eq_eval_add f y (x-y)
  rw [add_sub_cancel] at h
  refine ⟨c*(x-y)+(derivative f).eval y,by linear_combination -h,?_⟩
  rw [map_add,map_mul,map_sub,hx,hy,sub_self,mul_zero,zero_add,derivative_map,at_residue ρ _ hy]

theorem simple [Finite R] (hr : LocalMap ρ) (f : R[X]) {a : K}
    (he : (f.map ρ).eval a = 0) (hd : (derivative (f.map ρ)).eval a ≠ 0) :
    ∃! x, ρ x = a ∧ f.eval x = 0 := by
  obtain ⟨u,hu⟩ := hr.onto a
  subst a
  exact zero_on_class ρ.toAddMonoidHom u (fun x => f.eval x)
    (fun _ hx => (at_residue ρ f hx).trans he) (by
      intro x y hx hy e
      obtain ⟨b,hb,hm⟩ := difference f (x := x) (y := y) (ρ := ρ) hx hy
      apply (hr.unit (a := b) (by rw [hm]; exact hd)).mul_left_cancel
      linear_combination e - hb)

theorem quadratic_term (f : R[X]) (u : R) (hu : (derivative f).eval u = 0) :
    ∃ b : R[X], (∀ z, f.eval (z+u) = f.eval u + z^2*b.eval z) ∧
      (derivative (derivative f)).eval u = 2*b.eval 0 := by
  have e : X^2 ∣ taylor u f - C (f.eval u) := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl|rfl <;> simp [taylor_coeff_zero,taylor_coeff_one,hu]
  obtain ⟨b,hb⟩ := e
  have eq := sub_eq_iff_eq_add.mp hb
  refine ⟨b,fun z => ?_,?_⟩
  · rw [← taylor_eval,eq,eval_add,eval_mul,eval_pow,eval_X,eval_C,add_comm]
  · rw [← taylor_coeff_zero,taylor_derivative,taylor_derivative,eq]
    simp [derivative_mul,derivative_pow]
    rw [← taylor_coeff_zero,taylor_zero]

variable [Fintype R] [DecidableEq R] [DecidableEq K]

omit [DecidableEq K] in
theorem parity_square (hr : LocalMap ρ) (h₂ : (2:K) ≠ 0) (v : R) :
    (squareCount v : ZMod 2) = if v = 0 then 1 else 0 := by
  let s := univ.filter (fun x : R => x^2 = v)
  have hn : ((s.filter (fun x => x ≠ 0)).card : ZMod 2) = 0 := by
    rw [← Nat.smul_one_eq_cast, ← sum_const]
    apply sum_involution (fun x _ => -x) (fun _ _ => by decide) _ _ (by intros; simp)
    · intro x hx _ he
      apply (mem_filter.mp hx).2
      apply (hr.unit (a := 2) (by rw [map_ofNat];exact h₂)).mul_left_cancel
      linear_combination -he
    · intro x hx; simpa [s] using hx
  have e : s.filter (fun x => x = 0) = if v = 0 then {0} else ∅ := by
    ext x
    by_cases h : x = 0
    · subst x; split <;> simp_all [s,eq_comm]
    · split <;> simp [h]
  rw [squareCount,← card_filter_add_card_filter_not (s := s) (fun x => x = 0),
    Nat.cast_add,hn,add_zero,e]
  split <;> simp

def localCount (ρ : R →+* K) (f : R[X]) (a : K) := #{x : R | ρ x = a ∧ f.eval x = 0}

theorem parity_local (hr : LocalMap ρ) (h₂ : (2:K) ≠ 0) (f : R[X]) {a : K}
    (he : (f.map ρ).eval a = 0) (hd : (derivative (f.map ρ)).eval a = 0)
    (hdd : (derivative (derivative (f.map ρ))).eval a ≠ 0) :
    (localCount ρ f a : ZMod 2) = if ∃ x, ρ x = a ∧ f.eval x = 0 ∧
      (derivative f).eval x = 0 then 1 else 0 := by
  classical
  rw [derivative_map] at hd hdd
  obtain ⟨u,⟨hu,hu'⟩,uniq⟩ := simple hr (derivative f) hd hdd
  obtain ⟨b,hb,hb'⟩ := quadratic_term f u hu'
  have hn : ρ (b.eval 0) ≠ 0 := by
    intro h
    apply hdd
    rw [derivative_map,← at_residue ρ _ hu,hb',map_mul,h,mul_zero]
  obtain ⟨v,hv⟩ := hr.onto (ρ (b.eval 0))⁻¹
  have hv' : ρ v ≠ 0 := by rw [hv]; exact inv_ne_zero hn
  have hz : ρ (-f.eval u) = 0 := by rw [map_neg,at_residue ρ _ hu,he,neg_zero]
  let B (z : R) := b.eval z
  have count : localCount ρ f a =
      #{z : R | ρ z = 0 ∧ z^2*B z = -f.eval u*(1:R)} := by
    refine card_bij' (fun x _ => x-u) (fun z _ => z+u) ?_ ?_ (by simp) (by simp)
    · intro x hx
      obtain ⟨_,hx',e⟩ := mem_filter.mp hx
      have h := hb (x-u)
      rw [sub_add_cancel,e] at h
      exact mem_filter.mpr ⟨mem_univ _,by rw [map_sub,hx',hu,sub_self],
        by unfold B; linear_combination -h⟩
    · intro z hz'
      obtain ⟨_,h,e⟩ := mem_filter.mp hz'
      exact mem_filter.mpr ⟨mem_univ _,by rw [map_add,h,hu,zero_add],
        by rw [hb];unfold B at e;linear_combination e⟩
  have hdif : HasDifference B := by
    intro x y
    obtain ⟨c,h⟩ := exists_mul_sq_add_linear_part_eq_eval_add b y (x-y)
    rw [add_sub_cancel] at h
    exact ⟨c*(x-y)+(derivative b).eval y,by unfold B;linear_combination -h⟩
  have rel (z) (h : ρ z = 0) : ρ (v*B z) = ρ 1 ∧ ρ (1:R) ≠ 0 := by
    have e : ρ (b.eval z) = ρ (b.eval 0) := by
      rw [at_residue ρ _ h,at_residue ρ _ (map_zero ρ)]
    simp only [B,map_mul,e,hv,inv_mul_cancel₀ hn,map_one,ne_eq,one_ne_zero,not_false_eq_true,and_self]
  rw [count,straighten hr h₂ hdif (c := fun _ => 1) (fun x y => ⟨0,by ring⟩)
    hz hv' rel,parity_square hr h₂]
  apply if_congr _ rfl rfl
  constructor
  · intro h
    exact ⟨u,hu,neg_eq_zero.mp ((hr.unit hv').mul_left_cancel (h.trans (mul_zero _).symm)),hu'⟩
  · rintro ⟨x,hx,hx',hx''⟩
    rw [← uniq x ⟨hx,hx''⟩,hx',neg_zero,mul_zero]

end CubicLifts.Family
