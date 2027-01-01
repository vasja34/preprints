import Klein.Oct.Upper
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-! Degree, faithfulness, and an explicit three-position obstruction at width two. -/
namespace Klein.Oct
open Matrix MulAction V

instance finiteG : Finite G := Finite.of_surjective ProjGenLinGroup.mk ProjGenLinGroup.mk_surjective

theorem card_group : Nat.card G = 5177544 := by
  have inj : Function.Injective (GeneralLinearGroup.scalar (Fin 2) : Fˣ →* L) := by
    intro x y eq
    apply Units.ext
    have t := congrArg (fun a : L => a.val (0 : Fin 2) (0 : Fin 2)) eq
    simpa using t
  have c : Nat.card (Subgroup.center L) = 172 := by
    rw [GeneralLinearGroup.center_eq_range_scalar,
      ← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv,Nat.card_units,Nat.card_zmod]
  have e := (Subgroup.center L).card_mul_index
  rw [c,Subgroup.index_eq_card,Matrix.card_GL_field,ZMod.card,Fin.prod_univ_two] at e
  change 172 * Nat.card G = 172 * 5177544 at e
  exact Nat.eq_of_mul_eq_mul_left (by decide) e

theorem degree : Nat.card X = 215731 := by
  have e := H.card_mul_index
  rw [Subgroup.index_eq_card,card_group,card_H] at e
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 24) e

instance nt : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by rw [degree]; decide)

def T : V := ⟨3,2,1,1⟩
def U : V := ⟨2,1,-2,0⟩
def t : G := project T (by decide)
def u : G := project U (by decide)
theorem rt : Rep t T := rep_project _ _
theorem ru : Rep u U := rep_project _ _

theorem mem_base (a b : G) : a⁻¹ * b * a ∈ H ↔ b • a • base = a • base := by
  have h := inside_stab base a b
  rwa [show stabilizer G base = H from stabilizer_quotient H] at h

theorem fix_base (a : G) : a • base = base ↔ a ∈ H := by
  simpa using (mem_base 1 a).symm

theorem two_fixed (g : G) (h : g • base = base) (k : g • t • base = t • base) : g = 1 := by
  obtain ⟨i,rfl⟩ := (show ∃ i, el i = g from (fix_base g).mp h)
  have e : allI (fun i =>
    decide (onList ((T.cj.prod (root i)).prod T) = true → i = 0)) = true := by decide +kernel
  have l := (onList_iff ((rt.inv.mul (rep_el i)).mul rt)).mpr ((mem_base t _).mpr k)
  have q : i = 0 := of_decide_eq_true (all_iff.mp e i) l
  exact q ▸ el_zero

theorem faithful : FaithfulSMul G X := by
  constructor
  intro a b h
  exact inv_mul_eq_one.mp (two_fixed (a⁻¹*b)
    ((diff_fix _ _ _).mpr (h _)) ((diff_fix _ _ _).mpr (h _)))

def alt : G := t * el 16 * t⁻¹

theorem overlap : (el 4)⁻¹ * alt = u * el 20 * u⁻¹ := by
  apply (same_iff ((rep_el 4).inv.mul ((rt.mul (rep_el 16)).mul rt.inv))
    ((ru.mul (rep_el 20)).mul ru.inv)).mp
  decide +kernel

theorem moves : el 4 • u • base ≠ u • base := by
  intro h
  have e := (onList_iff ((ru.inv.mul (rep_el 4)).mul ru)).mpr ((mem_base u _).mpr h)
  exact (by decide +kernel : ¬onList ((U.cj.prod (root 4)).prod U) = true) e

theorem lower : ¬RCLe G X 2 := by
  intro h
  obtain ⟨d,hd⟩ := pair_rule.mp h (el 4) alt
  have d0 := (hd base).1 (Or.inl ((fix_base _).mpr ⟨4,rfl⟩))
  have d1 : d • t • base = t • base := by
    apply (hd _).1
    right
    simp only [alt,mul_smul,inv_smul_smul,(fix_base _).mpr (show el 16 ∈ H from ⟨16,rfl⟩)]
  have agree : el 4 • u • base = alt • u • base := by
    apply (diff_fix _ _ _).mp
    simp only [overlap,mul_smul,inv_smul_smul,(fix_base _).mpr (show el 20 ∈ H from ⟨20,rfl⟩)]
  have m := (hd _).2 agree
  rw [two_fixed d d0 d1,one_smul] at m
  exact moves m.symm

theorem exact_three : ExactThree G X := ⟨upper,lower⟩

end Klein.Oct
