module

public import AbsoluteShtuka.Approximation.FiniteTerms
public import AbsoluteShtuka.Realization.ProductMinimality
public import Mathlib.Algebra.AlgebraicCard

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Approximation
open ArithmeticProofFramework ArithmeticProofFramework.MapRelIffMapInfTheory ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.RealValuedLattice AbsoluteShtuka.Realization
set_option maxHeartbeats 2000000
variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes) {i j : Type} [Fintype i] [Fintype j]

theorem count_field : Countable (AlgebraicClosureZMod p) := by
  let : Fact p.val.Prime := ⟨p.2⟩
  apply Set.countable_univ_iff.mp
  exact (Algebraic.countable (ZMod p.val) (AlgebraicClosure (ZMod p.val))).mono
    (fun x _ => Algebra.IsAlgebraic.isAlgebraic x)

/-- The one-sided reduction law becomes equality for permutations of coordinates. -/
theorem red_rename (e : i ≃ j) (S : A.M.Sub i) :
    supportEqAlgebraMap e (A.red p S) = A.red p (supportEqAlgebraMap e S) := by
  have l {u v : Type} [Fintype u] [Fintype v] (d : u ≃ v) (X : A.M.Sub u) :
      supportEqAlgebraMap d (A.red p X) ≤ A.red p (supportEqAlgebraMap d X) := by
    have h := (A.map_red_le_and_rel_le p (selImpl ℤ d.symm) X).1
    have k (R : Type) [CommRing R] : intMatrixCast R (selImpl ℤ d.symm) = selImpl R d.symm := by
      ext a b
      by_cases h : b = d.symm a <;> simp [intMatrixCast,selImpl,h]
    rw [k,k] at h
    change (A.red p X).comap (selImpl _ d) ≤ A.red p (X.comap (selImpl _ d))
    rwa [comap_submodule_eq_sel,comap_submodule_eq_sel]
  refine le_antisymm (l e S) ?_
  apply (supportEqAlgebraMap e.symm).le_iff_le.mp
  have h := l e.symm (supportEqAlgebraMap e S)
  have a : supportEqAlgebraMap e.symm (supportEqAlgebraMap e S) = S :=
    comap_submodule_eq_a_sub_order_iso e S
  have b : supportEqAlgebraMap e.symm (supportEqAlgebraMap e (A.red p S)) = A.red p S :=
    comap_submodule_eq_a_sub_order_iso e _
  rw [a] at h
  rw [b]
  exact h

/-- Special minimality is enough. Auxiliary labels need no separability assumption. -/
theorem special_dense (gen : SpecialMinimal A p) (j : Type) [Fintype j] :
    ∃ s : Set ((A.res p).M.Sub j), s.Countable ∧ ∀ U, U ∈ rankClosure s := by
  let : Countable (AlgebraicClosureZMod p) := count_field p
  choose C hC c using fun n => dense_terms A (Fin n)
  let B (n : ℕ) := (A.red p) '' (C n)
  let W (i : Type) [Fintype i] := {X | Term (D:=Fin) B i X}
  have stable : SubBotInfAppData (M:=(A.res p).M.toSubmoduleSystem) W :=
    ⟨fun i _ => .bot i, .inf, .sup, fun t _ => .map t, fun t _ => .comap t⟩
  let V (i : Type) [Fintype i] := rankClosure (L:=(A.res p).M.Sub i) (W i)
  have ops := FiniteMassSubmoduleSystem.closed_under_generated (M:=(A.res p).M) stable
  have base (n) (S : A.M.Sub (Fin n)) : A.red p S ∈ V (Fin n) := by
    intro ε he
    obtain ⟨X,x,d⟩ := c n S ε he
    exact ⟨_,Term.gen (C:=B) (D:=Fin) n ⟨X,x,rfl⟩,lt_of_le_of_lt
      (rank_distance_map_le (L:=A.M.Sub (Fin n)) (L':=(A.res p).M.Sub (Fin n))
        (A.red p).monotone (A.rank_red p) S X) d⟩
  have basic (i : Type) [Fintype i] (S : A.M.Sub i) : A.red p S ∈ V i := by
    let d := Fintype.equivFin i
    have h := ops.map (selImpl _ d) (base _ (supportEqAlgebraMap d S))
    rw [← red_rename] at h
    have r : (supportEqAlgebraMap d (A.red p S)).map (selImpl _ d) = A.red p S :=
      (comap_submodule_eq_sel d.symm _).symm.trans (comap_submodule_eq_a_sub_order_iso d _)
    rwa [r] at h
  have all := gen V ops (fun i _ => (s_inclusion_antisymm_eq (W i)).le)
    (fun i _ S _ => basic i S) j
  refine ⟨⋃ n, stage (D:=Fin) B n j,Set.countable_iUnion
    (fun n => stage_count (D:=Fin) B (fun k => (hC k).image _) n j),?_⟩
  intro U ε he
  have k : U ∈ V j := all.symm ▸ Set.mem_univ U
  obtain ⟨X,x,d⟩ := k ε he
  exact ⟨X,term_covered x,d⟩

theorem verified_dense (a : Verified A) (j : Type) [Fintype j] :
    ∃ s : Set ((A.res p).M.Sub j), s.Countable ∧ ∀ U, U ∈ rankClosure s :=
  special_dense A p (a.minimal.2 p).2 j

#print axioms count_field
#print axioms red_rename
#print axioms special_dense
#print axioms verified_dense
end AbsoluteShtuka.Approximation
