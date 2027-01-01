import Klein.Oct.Lower
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.Sylow

namespace Klein.Oct
open V
open scoped commutatorElement
set_option maxHeartbeats 700000

theorem comm1 : ⁅el 2,el 4⁆ = el 1 := by
  rw [commutatorElement_def, inv_ok, inv_ok, times_ok, times_ok, times_ok]
  exact congrArg el (by decide +kernel)

theorem comm2 : ⁅el 1,el 7⁆ = el 2 := by
  rw [commutatorElement_def, inv_ok, inv_ok, times_ok, times_ok, times_ok]
  exact congrArg el (by decide +kernel)

theorem sign_of_commute {a b : V} {x y : G} (r : Rep x a) (s : Rep y b)
    (m : x*y = y*x) : a.prod b = b.prod a ∨ a.prod b = sc (-1) (b.prod a) := by
  have h := r.mul s
  rw [m] at h
  obtain ⟨t,_,eq⟩ := (s.mul r).rescale h
  have val := congrArg V.N eq
  rw [N_sc,N_prod,N_prod,mul_comm a.N b.N] at val
  have st : t^2 = 1^2 := mul_right_cancel₀ (mul_ne_zero s.ne r.ne)
    (by rw [val.symm,one_pow,one_mul])
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp st with ht|ht
  · exact Or.inl (by rwa [ht,sc_one] at eq)
  · exact Or.inr (ht ▸ eq)

theorem neg_eq_imp {x : F} (h : x = -x) : x = 0 :=
  (mul_eq_zero.mp (show 2*x=0 by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h)).resolve_left two

theorem central_square (g : G) (hi : el 1 * g = g * el 1) (hj : el 2 * g = g * el 2) :
    g * g = 1 := by
  obtain ⟨q,r⟩ := rep_all g
  have ri : Rep (el 1) ⟨0,1,0,0⟩ := Rep.unscale (s:=2)
    (by rw [show sc 2 ⟨0,1,0,0⟩ = root 1 by decide]; exact rep_el 1) two
  have rj : Rep (el 2) ⟨0,0,1,0⟩ := Rep.unscale (s:=2)
    (by rw [show sc 2 ⟨0,0,1,0⟩ = root 2 by decide]; exact rep_el 2) two
  suffices h : g⁻¹ = g by simpa only [h] using inv_mul_cancel g
  by_cases e : q.r = 0
  · have f : q.cj = sc (-1) q := by ext <;> simp [cj,sc,e]
    exact r.inv.unique (by rw [f]; exact r.scale (neg_ne_zero.mpr one_ne_zero))
  · have i := sign_of_commute ri r hi
    have j := sign_of_commute rj r hj
    simp only [prod,sc,zero_mul,mul_zero,zero_add,add_zero,zero_sub,sub_zero,one_mul,mul_one,
      neg_mul,neg_neg,V.mk.injEq] at i j
    rcases i with i|i
    · rcases j with j|j
      · have hi' : q.i = 0 := neg_eq_imp (by tauto)
        have hj' : q.j = 0 := neg_eq_imp (by tauto)
        have hk' : q.k = 0 := neg_eq_imp (by tauto)
        exact r.inv.unique (by rw [show q.cj = q by ext <;> simp [cj,hi',hj',hk']]; exact r)
      · exact False.elim (e (neg_eq_imp (by tauto)))
    · exact False.elim (e (neg_eq_imp (by tauto)))

theorem comm_cyclic {A : Type*} [Group A] (P : Subgroup A) [P.Normal] [IsCyclic P]
    (x y : A) (z : P) : ⁅x,y⁆ * z.val = z.val * ⁅x,y⁆ := by
  let f : A →* MulAut P := MulAut.conjNormal
  have t : f ⁅x,y⁆ = 1 := by
    apply (IsCyclic.mulAutMulEquiv P).injective
    rw [map_commutatorElement,map_commutatorElement,map_one,commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  have q : ⁅x,y⁆ * z.val * ⁅x,y⁆⁻¹ = z.val := by
    rw [← MulAut.conjNormal_apply]
    change ((f ⁅x,y⁆) z).val = z.val
    rw [t]
    rfl
  exact mul_inv_eq_iff_eq_mul.mp q

theorem no_large_normal {B : Subgroup G} (le : H ≤ B)
    {P : Subgroup B} [P.Normal] [IsCyclic P] (p : P) :
    p * p = 1 := by
  let m (i : I) : B := ⟨el i,le ⟨i,rfl⟩⟩
  have t (i j : I) : ⁅el i,el j⁆ * p.val.val = p.val.val * ⁅el i,el j⁆ := by
    exact congrArg B.subtype (comm_cyclic P (m i) (m j) p)
  exact Subtype.ext (Subtype.ext (central_square _ (comm1 ▸ t 2 4) (comm2 ▸ t 1 7)))

end Klein.Oct
