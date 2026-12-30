import Splitting.Arity
import Splitting.Closure

namespace Splitting.Logic
open Splitting Splitting.Term Splitting.Identities

def extent (d : Term) := (weight d).natAbs

def ceiling : List Term → Nat
  | [] => 0
  | h::L => max (extent h) (ceiling L)

theorem ceiling_bounds {h : Term} {L : List Term} (mem : h ∈ L) :
    extent h ≤ ceiling L := by
  induction L with
  | nil => simp at mem
  | cons x L ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.le_max_left _ _
    exact Nat.le_trans (ih mem) (Nat.le_max_right _ _)

theorem one_event (p : Matrix 1) :
    (∀ d, ¬ d ≃ₛ c → SomeAt d p) ∨
     ∃ n, ∀ d, n < extent d → ¬ SomeAt d p := by
  rcases one_dichotomy p with all | ⟨L,_,live,rep⟩
  · exact .inl all
  refine .inr ⟨ceiling L,?_⟩
  intro d gt hit
  have nz := (live_weight d).mpr (Int.natAbs_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) gt))
  obtain ⟨t,mem,dt⟩ := (rep _ nz).mp hit
  have pos := Int.natAbs_pos.mpr ((live_weight _).mp (live t mem))
  have bd : extent d ≤ extent t :=
    Nat.le_of_dvd pos (Int.natAbs_dvd_natAbs.mpr ((fits_weight _ _).mp dt))
  exact Nat.not_lt_of_ge (Nat.le_trans bd (ceiling_bounds mem)) gt

def LargeClass (S : Term → Prop) : Prop :=
  ∀ n : Nat, ∃ d, S d ∧ n < extent d

theorem unbounded_one {S : Term → Prop} (live : Live S) (big : LargeClass S)
    (p : Matrix 1) : ForcedIn S (fun d => SomeAt d p) ↔
      ∀ d, ¬ d ≃ₛ c → SomeAt d p := by
  refine ⟨fun yes => ?_,fun yes d h => yes d (live d h)⟩
  rcases one_event p with all | ⟨n,no⟩
  · exact all
  obtain ⟨d,mem,gt⟩ := big n
  exact False.elim (no d gt (yes d mem))

def wrote (n : Nat) := showForm (readInt n)

theorem wrote_extent (n : Nat) : extent (wrote n) = n := by
  simp [extent,wrote,weight_onto]

theorem wrote_live {n : Nat} (hn : 0 < n) : ¬ wrote n ≃ₛ c := by
  rw [live_weight, wrote, weight_onto]
  omega

theorem wrote_fits (i j : Nat) : Fits (wrote i) (wrote j) ↔ i ∣ j := by
  rw [fits_weight,wrote,wrote,weight_onto,weight_onto,Int.ofNat_dvd]

theorem missing_both {h : Nat} (hh : 1 < h) (n : Nat) :
    ∃ x y, n < extent x ∧ n < extent y ∧ ¬ x ≃ₛ c ∧ ¬ y ≃ₛ c ∧
         Fits (wrote h) x ∧ ¬ Fits (wrote h) y := by
  let r := h*(n+1)
  have lt : n < r := by
    unfold r
    rw [Nat.mul_comm]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_mul_of_pos_right _ (by omega))
  have dv : h ∣ r := ⟨_,rfl⟩
  refine ⟨wrote r,wrote (r+1),?_,?_,wrote_live (by omega),wrote_live (by omega),?_,?_⟩
  · rw [wrote_extent]; exact lt
  · rw [wrote_extent]; omega
  · exact (wrote_fits _ _).mpr dv
  rw [wrote_fits]
  intro yes
  have one := (Nat.dvd_add_right dv).mp yes
  exact Nat.not_lt_of_ge (Nat.le_of_dvd (by decide) one) hh

theorem witness_gap {h : Nat} (hh : 1 < h) :
    ∃ p : Matrix 2, (∀ d, ¬ d ≃ₛ c → (SomeAt d p ↔ ¬ Fits (wrote h) d)) ∧
    ∀ q : Matrix 1, ∀ n : Nat, ∃ d, n < extent d ∧ ¬ d ≃ₛ c ∧
          ¬ (SomeAt d p ↔ SomeAt d q) := by
  obtain ⟨p,ok⟩ := constructed_barrier (wrote h) (wrote_live (by omega))
  refine ⟨p,ok,?_⟩
  intro q n
  rcases one_event q with all|⟨m,ev⟩
  · obtain ⟨x,_,gt,_,nx,_,hit,_⟩ := missing_both hh n
    exact ⟨x,gt,nx,fun agree => (ok x nx).mp (agree.mpr (all x nx)) hit⟩
  obtain ⟨_,y,_,gt,_,ny,_,miss⟩ := missing_both hh (max n m)
  exact ⟨y,by omega,ny,fun agree => ev y (by omega) (agree.mp ((ok y ny).mpr miss))⟩

/-- A class on which every one-variable common law transfers to all
    nonzero products, while a two-variable law fails to transfer. -/
theorem strict_classes {h : Nat} (hh : 1 < h) (b : Nat) :
    ∃ S, Live S ∧ LargeClass S ∧ (∀ d, S d → b < extent d) ∧
      (∀ q : Matrix 1, ForcedIn S (fun d => SomeAt d q) →
       ∀ d, ¬ d ≃ₛ c → SomeAt d q) ∧
       ∃ p : Matrix 2, ForcedIn S (fun d => SomeAt d p) ∧
       ∀ n, ∃ d, n < extent d ∧ ¬ d ≃ₛ c ∧ ¬ SomeAt d p := by
  let S := fun d => ¬ d ≃ₛ c ∧ b < extent d ∧ ¬ Fits (wrote h) d
  have live : Live S := fun _ t => t.1
  have big : LargeClass S := by
    intro n
    obtain ⟨_,y,_,gt,_,ny,_,miss⟩ := missing_both hh (max n b)
    exact ⟨y,⟨ny,by omega,miss⟩,by omega⟩
  obtain ⟨p,ok,_⟩ := witness_gap hh
  refine ⟨S,live,big,fun _ t => t.2.1,fun q => (unbounded_one live big q).mp,
    p,fun d t => (ok d t.1).mpr t.2.2,?_⟩
  intro n
  obtain ⟨x,_,gt,_,nx,_,hit,_⟩ := missing_both hh n
  exact ⟨x,gt,nx,fun yes => (ok x nx).mp yes hit⟩

/-- The two-witness gap vanishes on every finite sample of worlds.
    This does not bound the combined size of the interpolating formula. -/
theorem finite_imitation {n : Nat} (p : Matrix n) (L : List Term)
    (nz : ∀ d ∈ L, ¬ d ≃ₛ c) :
    ∃ q : Matrix 1, price q ≤ L.length ∧ ∀ d ∈ L, (SomeAt d q ↔ SomeAt d p) := by
  classical
  let Y := L.filter (fun e => decide (SomeAt e p))
  have mem (e : Term) : e ∈ Y ↔ e ∈ L ∧ SomeAt e p := by
    simp only [Y,List.mem_filter,decide_eq_true_eq]
  have valid : ∀ e ∈ Y, ¬ e ≃ₛ c := fun e he => nz e ((mem e).mp he).1
  refine ⟨listMatrix Y,?_,?_⟩
  · rw [list_price]
    exact List.length_filter_le _ _
  intro d hd
  rw [list_test d Y valid]
  constructor
  · rintro ⟨e,he,de⟩
    exact some_down (valid _ he) de p ((mem e).mp he).2
  · exact fun y => ⟨d,(mem d).mpr ⟨hd,y⟩,fits_refl d⟩

end Splitting.Logic
