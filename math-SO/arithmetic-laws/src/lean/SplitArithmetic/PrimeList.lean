import SplitArithmetic.Obstruction

/-! For deciding generation at the nominated e we need only
prime scales once the residue s is public. -/
namespace SplitArithmetic.Cost
open Finset

structure Data where
  m : ℤ
  t : ℤ
  n : ℤ
  s : ℤ
  pos : 0 < m
  definite : 0 < 4*n-t^2
  start : 0 ≤ s
  stop : s < m
  root : m ∣ poly t n s

def admits (D : Data) (T : Op) :=
  permitted D.m T ∧ request D.t D.n T ∧ D.m ∣ T.d-D.s

def promise (D : Data) (H : ℕ) (T : Op) := admits D T ∧ T.b.natAbs ≤ H

abbrev Key := ℕ × ℤ

def pool (D : Data) (H : ℕ) : Finset Key :=
  (range (H+1) ×ˢ Ico (0:ℤ) (D.m*H)).filter fun z =>
    z.1.Prime ∧ z.2 < D.m*z.1 ∧ D.m ∣ z.2-D.s ∧ D.m*z.1 ∣ poly D.t D.n z.2

variable {D : Data} {H : ℕ} {T : Op} {p : ℕ} {r : ℤ}

theorem listed : (p,r) ∈ pool D H ↔
    p.Prime ∧ p ≤ H ∧ 0 ≤ r ∧ r < D.m*p ∧ D.m ∣ r-D.s ∧ D.m*p ∣ poly D.t D.n r := by
  simp only [pool,mem_filter,mem_product,mem_range,mem_Ico]
  constructor
  · rintro ⟨⟨u,v,_⟩,a,t,s,l⟩
    exact ⟨a,by omega,v,t,s,l⟩
  rintro ⟨a,u,v,t,s,l⟩
  exact ⟨⟨by omega,v,t.trans_le (mul_le_mul_of_nonneg_left (by omega) D.pos.le)⟩,a,t,s,l⟩

theorem nodiv (a : admits D T) : T.b ≠ 0 := by
  have v : 0 < delta T := by rw [delta,a.2.1.1,a.2.1.2]; exact D.definite
  exact (nonzero_corners v).1

theorem at_d (a : admits D T) : poly D.t D.n T.d = -T.b*T.c := by
  rw [← a.2.1.1,← a.2.1.2]
  unfold trace det poly
  ring

def declines (D : Data) (T : Op) (z : Key) := ¬ shifted D.m T z.2 z.1

theorem find_prime (u : promise D H T) (g : ¬ reachAll T up) :
    ∃ z ∈ pool D H, shifted D.m T z.2 z.1 := by
  rw [at_unit,← Int.natCast_natAbs] at g
  obtain ⟨p,a,b⟩ := Nat.exists_prime_and_dvd (show T.b.natAbs ≠ 1 by omega)
  have z := Nat.le_of_dvd (Int.natAbs_pos.mpr (nodiv u.1)) b
  have v : (p:ℤ) ∣ T.b := Int.dvd_natAbs.mp (Nat.cast_dvd_cast b)
  have m := D.pos
  have n : 0 < (p:ℤ) := by exact_mod_cast a.pos
  let r := T.d % (D.m*p)
  have f : D.m*p ∣ T.d-r := ⟨T.d/(D.m*p), by
    unfold r
    have := Int.emod_add_mul_ediv T.d (D.m*p)
    omega⟩
  have e : D.m*p ∣ poly D.t D.n T.d := by
    rw [at_d u.1,mul_comm (-T.b)]
    exact mul_dvd_mul u.1.1 (dvd_neg.mpr v)
  have l : D.m ∣ r-D.s := by
    rw [show r-D.s = (T.d-D.s)-(T.d-r) by ring]
    exact dvd_sub u.1.2.2 (dvd_trans (dvd_mul_right _ _) f)
  refine ⟨(p,r),listed.mpr ⟨a,z.trans u.2,Int.emod_nonneg _ (by positivity),
    Int.emod_lt_of_pos _ (by positivity),l,(residue f).mp e⟩,?_⟩
  exact (shift_arithmetic _ _ _ _).mpr ⟨v,f⟩

theorem prime_decision (u : promise D H T) :
    reachAll T up ↔ ∀ z ∈ pool D H, declines D T z := by
  constructor
  · rintro e ⟨p,r⟩ g w
    have a := (listed.mp g).1
    have b := ((shift_arithmetic _ _ _ _).mp w).1
    have h : (p:ℤ) ∣ |T.b| := (dvd_abs _ _).mpr b
    rw [(at_unit T).mp e] at h
    have := Int.le_of_dvd one_pos h
    have := a.one_lt
    omega
  intro k
  by_contra g
  obtain ⟨z,l,h⟩ := find_prime u g
  exact k z l h

end SplitArithmetic.Cost
