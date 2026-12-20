module

public import AbsoluteShtuka.Recognition.Unary

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Recognition
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem Filter Topology
open scoped ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1800000
variable {R : Type} [CommRing R] {M N : Space R} {i j : Type} [Fintype i] [Fintype j]
namespace Pair
variable (P : Pair M N)
def flip : Pair N M where
  link y x := P.link x y
  zero := P.zero
  top := P.top
  meet a b := P.meet a b
  join a b := P.join a b
  map := by intro i j _ _ t x u a; exact P.map t a
  pre := by intro i j _ _ t x u a; exact P.pre t a
  sum a b := P.sum a b
  lim e a b := P.lim e b a
theorem reverse (h : P.Unary) : P.flip.Unary := fun a b q k => (h a b q k).symm
theorem single (h : P.Unary) {x : SubAt M i} {u v} (a : P.link x u) (b : P.link x v) : u = v :=
  le_antisymm (N.strict ((P.index h a b).symm.trans (M.rel_eq_zero_of_le le_rfl)))
    (N.strict ((P.index h b a).symm.trans (M.rel_eq_zero_of_le le_rfl)))

def dom (i : Type) [Fintype i] := {x : SubAt M i | ∃ u, P.link x u}
theorem linear : SubBotInfAppData (M:=M.toSubmoduleSystem) P.dom where
  bot i _ := ⟨_,P.zero i⟩
  inf := by rintro i _ _ _ ⟨u,a⟩ ⟨v,b⟩; exact ⟨_,P.meet a b⟩
  sup := by rintro i _ _ _ ⟨u,a⟩ ⟨v,b⟩; exact ⟨_,P.join a b⟩
  map := by rintro i j _ _ t _ ⟨u,a⟩; exact ⟨_,P.map t a⟩
  comap := by rintro i j _ _ t _ ⟨u,a⟩; exact ⟨_,P.pre t a⟩

theorem lift (h : P.Unary) {x : ℕ → SubAt M i} {u : ℕ → SubAt N i} {a}
    (l : ∀ n, P.link (x n) (u n)) (s : Goes M x a) :
    ∃ b, Goes N u b ∧ P.link a b := by
  have c := (EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mpr s).cauchySeq
  have d : CauchySeq u := by
    rw [EMetric.cauchySeq_iff] at c ⊢
    intro ε e
    obtain ⟨n,k⟩ := c ε e
    refine ⟨n,fun m b j t => ?_⟩
    rw [EMetricSpaceEqOfEdistEqZeroTheory.edist_eq_rel,← P.index h (l m) (l j),← P.index h (l j) (l m)]
    exact k m b j t
  obtain ⟨b,r⟩ := cauchySeq_tendsto_of_complete d
  exact ⟨b,EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mp r,P.lim l s (EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mp r)⟩

theorem closed (h : P.Unary) (i : Type) [Fintype i] : IsClosed (P.dom i) := by
  apply IsSeqClosed.isClosed
  intro x a hx ha
  choose u hu using (show ∀ n, ∃ u, P.link (x n) u from hx)
  obtain ⟨b,_,l⟩ := P.lift h hu (EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mp ha)
  exact ⟨b,l⟩

open FiniteMassSubmoduleSystem RealValuedLattice in
theorem finite {A B : FiniteMassSubmoduleSystem.{0} R} (D : Pair A.toCompleteMeasuredSubmoduleSystem B.toCompleteMeasuredSubmoduleSystem) (h : D.Unary)
    (i : Type) [Fintype i] : rankClosure (L:=A.Sub i) (D.dom i) ⊆ D.dom i := by
  intro x hx
  apply (D.closed h i).closure_subset
  rw [EMetric.mem_closure_iff]
  intro ε e
  obtain ⟨δ,a,b⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp e
  obtain ⟨y,m,k⟩ := hx δ (by exact_mod_cast a)
  refine ⟨y,m,lt_trans ?_ b⟩
  rw [EMetricSpaceEqOfEdistEqZeroTheory.edist_eq_rel,← ENNReal.toReal_lt_toReal
    (ENNReal.add_ne_top.mpr ⟨rel_distinct x y,rel_distinct y x⟩) ENNReal.coe_ne_top,
    ENNReal.toReal_add (rel_distinct x y) (rel_distinct y x),ENNReal.coe_toReal]
  rw [rank_distance_eq_rel_add_rel] at k
  rw [← A.rel_inf x y,← A.rel_inf y x,rel_eq_sub inf_le_left,rel_eq_sub inf_le_left]
  exact k

#print axioms single
#print axioms lift
#print axioms finite
end Pair
end AbsoluteShtuka.Recognition
