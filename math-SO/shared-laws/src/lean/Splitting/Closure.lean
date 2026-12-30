import Splitting.Syntax
import Splitting.Roots

namespace Splitting.Logic
open Splitting Splitting.Term Splitting.Identities

variable {S T : Term → Prop}

/-- This proof uses the coordinate check from the article only to certify
    the finite construction of the two assembly expressions. The statement
    quantifies over actual assembly variables and compares classes by Fits. -/
theorem constructed_barrier : Barrier := by
  intro h hh
  obtain ⟨L, good, all⟩ := complete_blocks ((live_weight _).mp hh)
  have locals : ∀ b ∈ L, b.2 ≠ 0 ∧ ∃ r s : Int, ∀ u : Int,
      barrierTest b.1 r s b.2 u ↔ ¬ b.1 ^ b.2 ∣ u := by
    intro b mem
    obtain ⟨prime, k⟩ := good b mem
    obtain ⟨r, s, _, _, works⟩ := prime_power_tests prime
    exact ⟨k, r, s, works b.2 k⟩
  obtain ⟨p, formula⟩ := finite_barrier L locals
  refine ⟨p, fun d hd => ?_⟩
  rw [formula d hd, fits_weight, all (weight d)]

/-- All four inclusions carry truth from S to T. -/
theorem class_orders (hs : Live S) (ht : Live T) :
    (MaySome S T ↔ DownCover S T) ∧ (MustAll S T ↔ DownCover T S) ∧
    (MustSome S T ↔ UpCover T S) ∧ (MayAll S T ↔ UpCover S T) :=
  ⟨may_some_iff hs T, must_all_iff ht S, must_some_iff constructed_barrier hs ht, may_all_iff constructed_barrier hs ht⟩

/-- The quantification over formulas of unbounded arity reduces to one
    syntax variable for possible existential laws. -/
theorem may_some_one (hs : Live S) (T : Term → Prop) :
    MaySome S T ↔ ∀ p : Matrix 1, PossibleIn S (fun d => SomeAt d p) →
      PossibleIn T (fun d => SomeAt d p) := by
  refine ⟨fun all => all 1, fun transfer => (may_some_iff hs T).mpr ?_⟩
  intro e se
  have he := hs e se
  obtain ⟨d, td, ok⟩ := transfer (scalarMatrix e)
    ⟨e, se, (principal_test he e).mpr (fits_refl e)⟩
  exact ⟨d, td, (principal_test he d).mp ok⟩

theorem must_all_one (ht : Live T) (S : Term → Prop) :
    MustAll S T ↔ ∀ p : Matrix 1, ForcedIn S (fun d => AllAt d p) →
      ForcedIn T (fun d => AllAt d p) := by
  refine ⟨fun all => all 1, fun transfer => (must_all_iff ht S).mpr ?_⟩
  intro e te
  have he := ht e te
  apply Classical.byContradiction
  intro missing
  have allS : ForcedIn S (fun d => AllAt d (.neg (scalarMatrix e))) :=
    fun d sd => (all_not _ _).mpr (fun ok => missing ⟨d, sd, (principal_test he d).mp ok⟩)
  exact (all_not _ _).mp (transfer _ allS e te) ((principal_test he e).mpr (fits_refl e))

/-- The two-witness restriction concerns the arity needed to test the
    consequence relation between two classes. It says nothing about
    eliminating variables from each individual law. -/
theorem must_some_two (hs : Live S) (ht : Live T) :
    MustSome S T ↔ ∀ p : Matrix 2, ForcedIn S (fun d => SomeAt d p) →
      ForcedIn T (fun d => SomeAt d p) := by
  refine ⟨fun all => all 2, fun transfer => must_some_of_cover hs ?_⟩
  intro e te
  have he := ht e te
  obtain ⟨p, probe⟩ := constructed_barrier e he
  apply Classical.byContradiction
  intro missing
  have allS : ForcedIn S (fun d => SomeAt d p) :=
    fun d sd => (probe d (hs d sd)).mpr (fun ed => missing ⟨d, sd, ed⟩)
  exact (probe e he).mp (transfer p allS e te) (fits_refl e)

theorem may_all_two (hs : Live S) (ht : Live T) :
    MayAll S T ↔ ∀ p : Matrix 2, PossibleIn S (fun d => AllAt d p) →
      PossibleIn T (fun d => AllAt d p) := by
  refine ⟨fun all => all 2, fun transfer => may_all_of_cover ht ?_⟩
  intro e se
  have he := hs e se
  obtain ⟨p, probe⟩ := constructed_barrier e he
  have yes := (all_not p e).mpr (fun ok => (probe e he).mp ok (fits_refl e))
  obtain ⟨d, td, ok⟩ := transfer (.neg p) ⟨e, se, yes⟩
  exact ⟨d, td, Classical.byContradiction
    (fun no => (all_not p d).mp ok ((probe d (ht d td)).mpr no))⟩

end Splitting.Logic
