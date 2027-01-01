import Klein.Family.Primitive
import Klein.Family.Residues
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! The all-prime octahedral theorem, including existence, primitivity,
both sides, both readings of the action, and unbounded prime witnesses. -/
namespace Klein
open MulAction Family
open scoped MatrixGroups
set_option maxHeartbeats 1500000

/-- A structural criterion for all the octahedral stabilizers in the
PGL₂(p) case of Hudson 7.4.2. No maximality hypothesis is needed. -/
theorem pgl_s4 (p : ℕ) (pr : Nat.Prime p) (large : 7 < p)
    (mixed : p % 8 = 3 ∨ p % 8 = 5)
    (J : Subgroup PGL(2,ZMod p)) (e : J ≃* Equiv.Perm (Fin 4)) :
    IsCoatom J ∧
    IsPreprimitive PGL(2,ZMod p) (PGL(2,ZMod p) ⧸ J) ∧
    FaithfulSMul PGL(2,ZMod p) (PGL(2,ZMod p) ⧸ J) ∧
    IsPreprimitive PGL(2,ZMod p) (Conjugates J) ∧
    FaithfulSMul PGL(2,ZMod p) (Conjugates J) ∧
    Nat.card (Conjugates J) = p*((p-1)*(p+1))/24 ∧
    (ExactThree PGL(2,ZMod p) (PGL(2,ZMod p) ⧸ J) ↔ ¬SquareCase p) ∧
    (ExactFour PGL(2,ZMod p) (PGL(2,ZMod p) ⧸ J) ↔ SquareCase p) ∧
    (ExactThree PGL(2,ZMod p) (Conjugates J) ↔ ¬SquareCase p) ∧
    (ExactFour PGL(2,ZMod p) (Conjugates J) ↔ SquareCase p) ∧
    (ExactThree PGL(2,ZMod p) (Conjugates J) ↔ p % 840 ∈ classes) ∧
    (ExactFour PGL(2,ZMod p) (Conjugates J) ↔ p % 840 ∉ classes) := by
  let : Fact p.Prime := ⟨pr⟩
  let : Large p := ⟨large⟩
  let : Mixed p := ⟨mixed⟩
  obtain ⟨m,a,b,c,d⟩ := primitivity J e
  obtain ⟨r,s,u,v⟩ := family_bounds J e
  refine ⟨m,a,b,c,d,?_,r,s,u,v,congruence J e⟩
  obtain ⟨_,f,_⟩ := Conjugates.coset_equivalent (normalizer_s4 J e)
  have n : Nat.card J = 24 :=
    (Nat.card_congr (e.trans (octahedral p).symm).toEquiv).trans card_H
  have eq := J.card_mul_index
  rw [n,Subgroup.index_eq_card,Nat.card_congr f,card_group] at eq
  exact (Nat.div_eq_of_eq_mul_right (by decide) eq.symm).symm

def Realized (p k : ℕ) : Prop :=
  ∃ J : Subgroup PGL(2,ZMod p), IsCoatom J ∧ Nonempty (J ≃* Equiv.Perm (Fin 4)) ∧
    IsPreprimitive PGL(2,ZMod p) (Conjugates J) ∧
    FaithfulSMul PGL(2,ZMod p) (Conjugates J) ∧
    RCLe PGL(2,ZMod p) (Conjugates J) k ∧ ¬ RCLe PGL(2,ZMod p) (Conjugates J) (k-1)

theorem octahedral_exists (p : ℕ) (pr : p.Prime) (l : 7 < p)
    (m : p % 8 = 3 ∨ p % 8 = 5) :
    (Realized p 3 ↔ p%840 ∈ classes) ∧ (Realized p 4 ↔ p%840 ∉ classes) := by
  let : Fact p.Prime := ⟨pr⟩
  let : Large p := ⟨l⟩
  let : Mixed p := ⟨m⟩
  obtain ⟨a,_,_,c,d⟩ := primitivity (H p) (octahedral p)
  obtain ⟨x,y⟩ := congruence (H p) (octahedral p)
  constructor
  · refine ⟨?_,fun h => ⟨H p,a,⟨octahedral p⟩,c,d,x.mpr h⟩⟩
    rintro ⟨J,_,⟨e⟩,_,_,r⟩
    exact (congruence J e).1.mp r
  · refine ⟨?_,fun h => ⟨H p,a,⟨octahedral p⟩,c,d,y.mpr h⟩⟩
    rintro ⟨J,_,⟨e⟩,_,_,r⟩
    exact (congruence J e).2.mp r

theorem least_exception :
    Realized 173 3 ∧ ∀ p : ℕ, p.Prime → 7 < p → (p%8 = 3 ∨ p%8 = 5) →
      Realized p 3 → 173 ≤ p := by
  refine ⟨(octahedral_exists 173 (by decide +kernel) (by decide) (by decide)).1.mpr
    (by decide +kernel),?_⟩
  exact fun p hp hl hm r => first_possible ((octahedral_exists _ hp hl hm).1.mp r)

/-- Unbounded exceptions in *each* of the twelve arithmetic progressions. -/
theorem unbounded_exceptions (a : ℕ) (ha : a ∈ classes) (n : ℕ) :
    ∃ p > n, Nat.Prime p ∧ 7 < p ∧ (p%8 = 3 ∨ p%8 = 5) ∧ p%840 = a ∧ Realized p 3 := by
  have t : classes.all (fun a => decide (a < 840 ∧ a.Coprime 840)) = true := by decide +kernel
  obtain ⟨small,cop⟩ := of_decide_eq_true (List.all_eq_true.mp t a ha)
  obtain ⟨p,hi,pr,eq⟩ := Nat.forall_exists_prime_gt_and_modEq (max n 7) (by decide) cop
  have r : p%840 = a := Eq.trans eq (Nat.mod_eq_of_lt small)
  have inC : p%840 ∈ classes := r.symm ▸ ha
  have m := ((residue_table _).mpr inC).1
  exact ⟨p,by omega,pr,by omega,m,r,(octahedral_exists _ pr (by omega) m).1.mpr inC⟩

theorem unbounded_four (n : ℕ) : ∃ p > n, Nat.Prime p ∧ 7 < p ∧
    (p%8 = 3 ∨ p%8 = 5) ∧ p%840 = 11 ∧ Realized p 4 := by
  obtain ⟨p,hi,pr,eq⟩ := Nat.forall_exists_prime_gt_and_modEq (max n 7)
    (by decide : 840 ≠ 0) (by decide : Nat.Coprime 11 840)
  have r : p%840 = 11 := eq
  have m : p%8 = 3 ∨ p%8 = 5 := by omega
  exact ⟨p,by omega,pr,by omega,m,r,(octahedral_exists _ pr (by omega) m).2.mpr
    (by rw [r]; decide +kernel)⟩

end Klein

