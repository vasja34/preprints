import Klein.Family.Normalizer
import Klein.Oct.Central
import Mathlib.Data.Nat.Prime.Factorial

/-! An overgroup whose order is divisible by the characteristic has small index. -/
namespace Klein.Family
open Matrix MulAction
open scoped commutatorElement
set_option maxHeartbeats 1200000
variable {p : ℕ} [Fact p.Prime] [Large p]

theorem card_group : Nat.card (G p) = p * ((p - 1)*(p+1)) := by
  have l : 7 < p := Large.gt
  have inj : Function.Injective (GeneralLinearGroup.scalar (Fin 2) : (F p)ˣ →* L p) := by
    intro x y eq
    apply Units.ext
    have t := congrArg (fun a : L p => a.val (0 : Fin 2) (0 : Fin 2)) eq
    simpa using t
  have c : Nat.card (Subgroup.center (L p)) = p-1 := by
    rw [GeneralLinearGroup.center_eq_range_scalar,
      ← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv,Nat.card_units,Nat.card_zmod]
  have e := (Subgroup.center (L p)).card_mul_index
  rw [c,Subgroup.index_eq_card,Matrix.card_GL_field,ZMod.card,Fin.prod_univ_two] at e
  change (p-1) * Nat.card (G p) = (p^2-p^0)*(p^2-p^1) at e
  have eq : p^2 - 1 = (p-1)*(p+1) := by
    have : p ≥ 1 := by omega
    obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le this
    rw [hq,Nat.add_sub_cancel_left]
    exact Nat.sub_eq_of_eq_add (by ring)
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p-1)
  rw [e,pow_zero,pow_one,eq,show p^2-p = p*(p-1) by rw [Nat.mul_sub,mul_one,sq]]
  ring

theorem comm1 : ⁅el p 2,el p 4⁆ = el p 1 := by
  rw [commutatorElement_def, inv_ok, inv_ok, times_ok, times_ok, times_ok]
  exact congrArg (el p) (by decide +kernel)

theorem comm2 : ⁅el p 1,el p 7⁆ = el p 2 := by
  rw [commutatorElement_def, inv_ok, inv_ok, times_ok, times_ok, times_ok]
  exact congrArg (el p) (by decide +kernel)

theorem central_exponent (g : G p) (hi : el p 1 * g = g * el p 1)
    (hj : el p 2 * g = g * el p 2) : g * g = 1 := by
  rcases central g hi hj with rfl|rfl|rfl|rfl
  · exact one_mul _
  all_goals exact axis_square (by decide)

variable {C : Subgroup (G p)}
theorem no_large_normal (le : H p ≤ C) {P : Subgroup C} [P.Normal] [IsCyclic P] (x : P) :
    x * x = 1 := by
  let m (i : I) : C := ⟨el p i,le ⟨i,rfl⟩⟩
  have t (i j : I) : ⁅el p i,el p j⁆ * x.val.val = x.val.val * ⁅el p i,el p j⁆ := by
    exact congrArg C.subtype (Oct.comm_cyclic P (m i) (m j) x)
  exact Subtype.ext (Subtype.ext (central_exponent _ ((comm1 (p:=p)) ▸ t 2 4) ((comm2 (p:=p)) ▸ t 1 7)))

theorem small_index (h : H p ≤ C) (d : p ∣ Nat.card C) : C.index < p := by
  have hp : p.Prime := Fact.out
  have l : 7 < p := Large.gt
  obtain ⟨k,e⟩ := d
  have ek : k*C.index = (p-1)*(p+1) := by
    have s := C.card_mul_index
    rw [e,card_group,mul_assoc] at s
    exact Nat.eq_of_mul_eq_mul_left hp.pos s
  have nk : ¬p ∣ k := by
    intro u
    have d' : p ∣ (p-1)*(p+1) := ek ▸ (dvd_mul_of_dvd_left u C.index)
    rcases hp.dvd_mul.mp d' with a|b
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) a
    · exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp b)
  let Q : Sylow p C := Classical.choice (Sylow.nonempty)
  let P := Q.toSubgroup
  have cp : Nat.card P = p := by
    have kn : k ≠ 0 := fun f => nk (f ▸ dvd_zero p)
    rw [show P = Q.toSubgroup from rfl, Sylow.card_eq_multiplicity,e,
      Nat.factorization_mul hp.ne_zero kn]
    simp [hp.factorization_self,Nat.factorization_eq_zero_of_not_dvd nk]
  have ind : P.index = k := by
    have u := P.card_mul_index
    rw [cp,e] at u
    exact Nat.eq_of_mul_eq_mul_left hp.pos u
  have many : p+1 ≤ Nat.card (Sylow p C) := by
    by_contra! low
    have count : Nat.card (Sylow p C) = 1 :=
      le_antisymm ((card_sylow_modEq_one p C).le_of_lt_add (by omega)) Nat.card_pos
    let : Subsingleton (Sylow p C) := (Nat.card_eq_one_iff_unique.mp count).1
    let : P.Normal := Q.normal_of_subsingleton
    let : IsCyclic P := isCyclic_of_prime_card cp
    obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=P)
    have u := orderOf_dvd_of_pow_eq_one (show x^2 = 1 by rw [sq]; exact no_large_normal h x)
    rw [hx,cp] at u
    exact (by omega : 2 < p).not_ge (Nat.le_of_dvd (by decide) u)
  have dv : Nat.card (Sylow p C) ∣ k := ind ▸ (Q.card_dvd_index : _ ∣ P.index)
  have hk : 0 < k := Nat.pos_of_ne_zero (fun f => nk (f ▸ dvd_zero p))
  have lo := many.trans (Nat.le_of_dvd hk dv)
  have u : C.index * (p+1) ≤ (p-1)*(p+1) := by
    rw [← ek,mul_comm C.index]
    exact Nat.mul_le_mul_right _ lo
  have := Nat.le_of_mul_le_mul_right u (by omega)
  omega

omit [Large p] in
theorem torsion_in (lt : C.index < p) (g : G p) (h : g^p = 1) : g ∈ C := by
  let f := MulAction.toPermHom (G p) (G p ⧸ C)
  have d := orderOf_dvd_of_pow_eq_one (show (f g)^p = 1 by rw [← map_pow,h,map_one])
  have hp : p.Prime := Fact.out
  rcases (Nat.dvd_prime hp).mp d with u|v
  · have m := orderOf_eq_one_iff.mp u
    have a : g ∈ stabilizer (G p) ((1 : G p) : G p ⧸ C) := by
      rw [mem_stabilizer_iff]
      exact DFunLike.congr_fun m ((1 : G p) : G p ⧸ C)
    rwa [stabilizer_quotient] at a
  · have m := orderOf_dvd_natCard (f g)
    rw [v,Nat.card_perm,← Subgroup.index_eq_card] at m
    exact False.elim (lt.not_ge (hp.dvd_factorial.mp m))

end Klein.Family

