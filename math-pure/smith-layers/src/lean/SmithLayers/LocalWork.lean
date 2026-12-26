module

public import SmithLayers.Validation
public import SmithLayers.ScalarCases

@[expose] public section

noncomputable section
namespace SmithLayers.Local

open ArithmeticProofFramework IsLocalRing SmithLayers.Integral SmithLayers.Measure
open scoped Pointwise
variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B] [DecidableEq I] [DecidableEq J]
 (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
 (p : Nat.Primes) (u : Irreducible (p.val : R))

namespace Presentation
open Finset
variable (X Y : Presentation J)
def arity (X : Presentation J) := Fintype.card X.vars

theorem arities (i : ℕ) :
    arity ((divide p)^[i] X) = arity X + i * Fintype.card J := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul,← add_assoc,← ih]
    unfold arity divide
    dsimp
    exact Fintype.card_sum

theorem dimensions (i : ℕ) :
    arity ((divide p)^[i] (joint X Y)) = arity X + arity Y + i * Fintype.card J ∧
    arity ((divide p)^[i] Y) = arity Y + i * Fintype.card J := by
  rw [arities,arities,arity,joint]
  dsimp
  rw [Fintype.card_sum]
  exact ⟨rfl,rfl⟩

/-- A read request contains the actual presentation, including its growing domain. -/
def request (i : ℕ) (upper : Bool) : Presentation J :=
  (divide p)^[i] (if upper then joint X Y else Y)

def logbook (n : ℕ) : List (Presentation J) :=
  (List.range n).flatMap fun i => [request p X Y i true,request p X Y i false]

theorem reads (n : ℕ) : (logbook p X Y n).length = 2*n ∧
    ((logbook p X Y n).flatMap fun _ => List.replicate (Fintype.card J) ()).length =
      2 * Fintype.card J * n := by
  induction n with
  | zero => simp [logbook]
  | succ n ih =>
    unfold logbook at *
    simp only [List.range_succ,List.flatMap_append,List.length_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_cons,List.length_nil,
      List.length_replicate,ih.1,ih.2]
    constructor <;> ring

open Classical in
theorem two_places (j : J) :
    let A := Matrix.fromCols (divide p X).out (mulId J (p.val : ℤ))
    ∀ k, A j k = (if k = Sum.inl (Sum.inr j) then (1 : ℤ) else 0) +
      (if k = Sum.inr j then (p.val : ℤ) else 0) := by
  classical
  intro A k
  rcases k with (i|k)|k
  · simp [A,divide,snd]
  · simp [A,divide,snd,Matrix.one_apply,eq_comm]
  · change ((p.val : ℤ) • (1 : Matrix J J ℤ)) j k = _
    rw [Matrix.smul_apply,Matrix.one_apply]
    simp [mul_ite,eq_comm]


def upperAt (i : ℕ) := (request p X Y i true).rank R
def lowerAt (i : ℕ) := (request p X Y i false).rank R

include u
theorem actual (i : ℕ) :
    (upperAt R p X Y i, lowerAt R p X Y i) =
      ((meter u J).readAt (X.image R ⊔ Y.image R) i, (meter u J).readAt (Y.image R) i) :=
  Meter.response (observer R p u) X Y i

theorem size_ok (i : ℕ) : upperAt R p X Y i ≤ Fintype.card J := by
  have e := congrArg Prod.fst (actual R p u X Y i)
  dsimp only at e
  rw [e]
  have t := (meter u J).ordered
    (show ((meter u J).lift^[i] (X.image R ⊔ Y.image R)) ≤ ⊤ from le_top)
  exact t.trans_eq (by simpa only [Meter.readAt,Function.iterate_zero_apply,start,
    nonpos_iff_eq_zero,↓reduceIte] using visible (I:=J) u 0 0)

theorem lower_bound (i : ℕ) : lowerAt R p X Y i ≤ upperAt R p X Y i := by
  obtain ⟨a,b⟩ := Prod.mk.inj (actual R p u X Y i)
  rw [a,b]
  exact (meter u J).ordered ((lift_mono.iterate i) le_sup_right)

theorem checkpoint (n : ℕ) :
    Observer.validate (Fintype.card J) (upperAt R p X Y) (lowerAt R p X Y) n =
      some (Meter.run (observer R p u) X Y n) := by
  rw [Meter.program_exact,Meter.prefix_exact, Observer.accept]
  · congr 1
    apply sum_congr rfl
    intro i _
    obtain ⟨a,b⟩ := Prod.mk.inj (actual R p u X Y i)
    rw [a,b,Meter.gap];rfl
  intro i _
  refine ⟨lower_bound R p u X Y i,size_ok R p u X Y i,fun _ => ?_⟩
  obtain ⟨a,b⟩ := Prod.mk.inj (actual R p u X Y (i-1))
  obtain ⟨c,d⟩ := Prod.mk.inj (actual R p u X Y i)
  rw [a,b,c,d]
  exact ⟨readings_grow u _ (Nat.sub_le _ _),readings_grow u _ (Nat.sub_le _ _)⟩

theorem bits (n : ℕ) :
    let total := Meter.run (observer R p u) X Y n
    total ≤ n*Fintype.card J ∧ total.size ≤ (n*Fintype.card J).size := by
  have e := checkpoint R p u X Y n
  unfold Observer.validate at e
  split at e
  · rw [← Option.some.inj e]
    exact Observer.accumulation _ _ _ _ fun i _ => size_ok R p u X Y i
  contradiction


theorem precision (n : ℕ) (η : ℝ) (a b : ℕ → ℝ)
    (s : ∀ i < n, |a i - upperAt R p X Y i| ≤ η)
    (t : ∀ i < n, |b i - lowerAt R p X Y i| ≤ η) :
    |(∑ i ∈ range n, (a i - b i)) - (Meter.run (observer R p u) X Y n : ℝ)| ≤ 2*n*η := by
  have e := checkpoint R p u X Y n
  unfold Observer.validate at e
  split at e
  case isFalse => contradiction
  rw [← Option.some.inj e,Nat.cast_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range n, (η+η) := by
      refine sum_le_sum fun i hi => ?_
      rw [Nat.cast_sub (lower_bound R p u X Y i),sub_sub_sub_comm]
      exact (abs_sub _ _).trans (add_le_add (s i (mem_range.mp hi)) (t i (mem_range.mp hi)))
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

end Presentation

end SmithLayers.Local
