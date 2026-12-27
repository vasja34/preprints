module

public import FourChannels.Joint
public import FourChannels.Exact

@[expose] public section
noncomputable section

namespace FourChannels.Marked
open Kind

inductive Pair
  | ab | ai | aj | bi | bj | ij
  deriving DecidableEq, Fintype

open Pair

def four : Finset Pair := {ai,bj,ij,ab}

theorem four_size : four.card = 4 ∧ Fintype.card Pair = 6 := by decide

variable {r k : ℕ}

def feature (ℓ : Nat.Primes) (t : ℝ) (x : Quad (Words r k)) : Pair → ℝ
  | ab => probe ℓ t x.a x.b
  | ai => probe ℓ t x.a x.i
  | aj => probe ℓ t x.a x.j
  | bi => probe ℓ t x.b x.i
  | bj => probe ℓ t x.b x.j
  | ij => probe ℓ t x.i x.j

def matchOn (ℓ : Nat.Primes) (t : ℝ) (s : Finset Pair) (x y : Quad (Words r k)) :=
  ∀ p ∈ s, feature ℓ t x p = feature ℓ t y p

def factors (ℓ : Nat.Primes) (t : ℝ) (s : Finset Pair) (U : Table (Words r k)) :=
  ∀ x y, matchOn ℓ t s x y → U x = U y

theorem factors.mono {ℓ : Nat.Primes} {t : ℝ} {s u : Finset Pair} {U : Table (Words r k)}
    (h : factors ℓ t s U) (e : s ⊆ u) : factors ℓ t u U :=
  fun x y a => h x y (fun p hp => a p (e hp))

/-- The calibration level is shared by all inputs. Only four readings are inspected. -/
def recover (m : ℕ) (lo : ℝ) (v : Pair → ℝ) : Kind → ℂ
  | identity => if v ai = lo ∧ v bj = lo then 1 else 0
  | dephase => if v ai = lo ∧ v bj = lo ∧ v ij = lo then 1 else 0
  | mixed => if v ab = lo ∧ v ij = lo then (m : ℂ)⁻¹ else 0
  | uniform => if v ij = lo then (m : ℂ)⁻¹ else 0

variable (h : 3 ≤ Fintype.card (Words r k)) (ℓ : Nat.Primes) {t : ℝ} (ht : 0 < t)
include h ht

theorem feature_orbit (x y : Quad (Words r k)) :
    matchOn ℓ t Finset.univ x y ↔ Same x y := by
  constructor
  · intro m
    have a (p : Pair) := m p (Finset.mem_univ _)
    exact ⟨(probe_eq h ℓ ht ..).mp (a ab),(probe_eq h ℓ ht ..).mp (a ai),
      (probe_eq h ℓ ht ..).mp (a aj),(probe_eq h ℓ ht ..).mp (a bi),
      (probe_eq h ℓ ht ..).mp (a bj),(probe_eq h ℓ ht ..).mp (a ij)⟩
  · rintro ⟨a,b,c,d,e,f⟩ p _
    cases p <;> simp [feature,probe_eq h ℓ ht,a,b,c,d,e,f]

theorem six_iff_invariant (U : Table (Words r k)) :
    factors ℓ t Finset.univ U ↔ Invariant U :=
  ⟨fun e x y a => e x y ((feature_orbit h ℓ ht x y).mpr a),
   fun e x y a => e x y ((feature_orbit h ℓ ht x y).mp a)⟩

theorem recover_all (z : Words r k) (x : Quad (Words r k)) (e : Kind) :
    recover (Fintype.card (Words r k)) (probe ℓ t z z) (feature ℓ t x) e =
      power (standard (Fin (r+2)) e) k x := by
  rw [standard_power]
  cases e <;> simp [recover,standard,feature,probe_eq h ℓ ht]

theorem four_enough (e : Kind) : factors ℓ t four (standard (Words r k) e) := by
  intro x y a
  have u := (probe_eq h ℓ ht x.a x.i y.a y.i).mp (a ai (by decide))
  have v := (probe_eq h ℓ ht x.b x.j y.b y.j).mp (a bj (by decide))
  have w := (probe_eq h ℓ ht x.i x.j y.i y.j).mp (a ij (by decide))
  have z := (probe_eq h ℓ ht x.a x.b y.a y.b).mp (a ab (by decide))
  cases e <;> simp [standard,u,v,w,z]

omit h ht in
theorem omitted (s : Finset Pair) {p : Pair} (hp : p ∉ s) {x y : Quad (Words r k)}
    (a : ∀ q, q ≠ p → feature ℓ t x q = feature ℓ t y q) : matchOn ℓ t s x y :=
  fun q hq => a q (fun e => hp (e ▸ hq))

theorem precisely_four (s : Finset Pair) :
    (∀ e : Kind, factors ℓ t s (standard (Words r k) e)) ↔ four ⊆ s := by
  refine ⟨fun f => ?_,fun e i => (four_enough h ℓ ht i).mono e⟩
  obtain ⟨z,w,zw⟩ := Fintype.exists_pair_of_one_lt_card (lt_of_lt_of_le (by decide : 1 < 3) h)
  obtain ⟨v,vz,vw⟩ := third_word h z w
  have nz : (Fintype.card (Words r k) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  intro p hp
  by_contra bad
  cases p
  case aj | bi => simp [four] at hp
  case ai =>
    have g := f identity ⟨z,w,z,w⟩ ⟨z,w,v,w⟩ (omitted ℓ s bad (by
      intro q ne
      cases q <;> simp [feature,probe_eq h ℓ ht,zw,Ne.symm zw,vz,vw,Ne.symm vw] at *))
    simp [standard,Ne.symm vz] at g
  case bj =>
    have g := f identity ⟨z,w,z,w⟩ ⟨z,w,z,v⟩ (omitted ℓ s bad (by
      intro q ne
      cases q <;> simp [feature,probe_eq h ℓ ht,zw,Ne.symm vz] at *))
    simp [standard,Ne.symm vw] at g
  case ij =>
    have g := f uniform ⟨z,z,w,w⟩ ⟨z,z,w,v⟩ (omitted ℓ s bad (by
      intro q ne
      cases q <;> simp [feature,probe_eq h ℓ ht,zw,Ne.symm vz] at *))
    exact inv_ne_zero nz (by simpa only [standard,Ne.symm vw,ite_true,ite_false,eq_self,
      and_self,false_and,not_false_eq_true] using g)
  case ab =>
    have g := f mixed ⟨w,w,z,z⟩ ⟨w,v,z,z⟩ (omitted ℓ s bad (by
      intro q ne
      cases q <;> simp [feature,probe_eq h ℓ ht,Ne.symm zw,vz] at *))
    exact inv_ne_zero nz (by simpa only [standard,Ne.symm vw,ite_true,ite_false,eq_self,
      and_self,false_and,not_false_eq_true] using g)

end FourChannels.Marked
