import Klein.Family.Count
import Klein.Family.Conjugacy

/-! Maximality of the octahedral subgroup for every mixed prime p > 7.
There is no appeal to a list of maximal subgroups. -/
namespace Klein.Family
open Q MulAction
open scoped commutatorElement
set_option maxHeartbeats 1200000
variable {p : ℕ} [Fact p.Prime] [Large p]

theorem no_small_orbit {C : Subgroup (G p)} (h : H p ≤ C) (a : Direction p) :
    3 ≤ Nat.card (orbit C a) := by
  by_contra! k
  let T := orbit C a
  let x : T := ⟨a,mem_orbit_self a⟩
  have pos : 0 < Nat.card T := @Nat.card_pos _ ⟨x⟩ _
  have dv : Nat.card (Equiv.Perm T) ∣ 2 := by
    rw [Nat.card_perm]
    rcases (show Nat.card T = 1 ∨ Nat.card T = 2 by change Nat.card T < 3 at k; omega) with e|e <;>
      rw [e] <;> decide
  let : IsCyclic (Equiv.Perm T) := isCyclic_of_card_dvd_prime dv
  let f := MulAction.toPermHom C T
  have comm (u v : C) : f ⁅u,v⁆ = 1 := by
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    let := IsCyclic.commGroup (α:=Equiv.Perm T)
    exact mul_comm _ _
  let m (i : I) : C := ⟨el p i,h ⟨i,rfl⟩⟩
  have fix (i j : I) : ⁅el p i,el p j⁆ • a = a :=
    congrArg Subtype.val (DFunLike.congr_fun (comm (m i) (m j)) x)
  have i := (a.fixed ri).mp (by rw [← comm1]; exact fix 2 4)
  have j := (a.fixed rj).mp (by rw [← comm2]; exact fix 1 7)
  simp only [qi,qj,prod,zero_mul,mul_zero,zero_add,add_zero,zero_sub,sub_zero,one_mul,mul_one,
    Q.mk.injEq] at i j
  have h₁ : a.vec.i = 0 := neg_eq_imp (by tauto)
  have h₂ : a.vec.j = 0 := neg_eq_imp (by tauto)
  have h₃ : a.vec.k = 0 := neg_eq_imp (by tauto)
  exact a.ne (by simp [N,dot,a.pure,h₁,h₂,h₃])

variable [Mixed p]
theorem char_free {C : Subgroup (G p)} (h : H p ≤ C) (d : ¬ p ∣ Nat.card C) : H p = C := by
  have mo := Subgroup.card_dvd_of_le h
  rw [card_H] at mo
  apply Subgroup.eq_of_le_of_card_ge h
  rw [card_H]
  refine le_of_eq (count_two C (Direction p) mo (Nat.le_of_dvd Nat.card_pos mo)
    (no_small_orbit h) ?_)
  intro g ng
  have n : g.val^p ≠ 1 := by
    intro e
    have b : g^p = 1 := Subtype.ext e
    have u := orderOf_dvd_of_pow_eq_one b
    have v := ((Nat.dvd_prime (show p.Prime from Fact.out)).mp u).resolve_left
      (fun k => ng (orderOf_eq_one_iff.mp k))
    exact d (dvd_trans (dvd_of_eq v.symm) (orderOf_dvd_natCard g))
  exact two_fixed_directions n

theorem maximal : IsCoatom (H p) := by
  constructor
  · intro e
    have h := card_H (p:=p)
    rw [e,Subgroup.card_top,card_group] at h
    have l : 7 < p := Large.gt
    have m := Nat.mul_le_mul (show 8 ≤ p by omega)
      (Nat.mul_le_mul (show 7 ≤ p-1 by omega) (show 9 ≤ p+1 by omega))
    omega
  · intro C h
    by_cases d : p ∣ Nat.card C
    · exact top_of_char h.le d
    · exact False.elim (h.ne (char_free h.le d))

omit [Mixed p] in
theorem nontrivialX : Nontrivial (X p) := ⟨_,_,moves⟩

theorem primitive : IsPreprimitive (G p) (X p) := by
  let := nontrivialX (p:=p)
  rw [← isCoatom_stabilizer_iff_preprimitive (G p) (base p)]
  exact (show stabilizer (G p) (base p) = H p from stabilizer_quotient (H p)).symm ▸ maximal

theorem primitivity (J : Subgroup (G p)) (e : J ≃* Equiv.Perm (Fin 4)) :
    IsCoatom J ∧ IsPreprimitive (G p) (G p ⧸ J) ∧ FaithfulSMul (G p) (G p ⧸ J) ∧
    IsPreprimitive (G p) (Conjugates J) ∧ FaithfulSMul (G p) (Conjugates J) := by
  let := primitive (p:=p)
  let := faithful (p:=p)
  let pr := (same_cosets J e).symm.primitive
  let fa := (same_cosets J e).symm.faithful
  have a := Conjugates.coset_equivalent (normalizer_s4 J e)
  let := nontrivialX (p:=p)
  let : Nontrivial (G p ⧸ J) := by
    obtain ⟨_,f,_⟩ := same_cosets J e
    exact f.symm.injective.nontrivial
  have m := (isCoatom_stabilizer_iff_preprimitive (G p) ((1 : G p) : G p ⧸ J)).mpr pr
  rw [stabilizer_quotient] at m
  exact ⟨m,pr,fa,a.primitive,a.faithful⟩

end Klein.Family

