module

public import UnaryHeights.Finite.Completion

@[expose] public section

/-! The one-place domain includes integral images of arbitrary rational subspaces. -/

noncomputable section
namespace HeightTest.FirstDepth
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison Filter Topology
open scoped ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory

variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i j : Type} [Fintype i] [Fintype j]
  {X X' : (place A p).Sub i} {Y Y' : (place B p).Sub i}

open MinimalSystems
set_option maxHeartbeats 850000

attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric
attribute [local instance 2200] PseudoMetricSpace.toPseudoEMetricSpace

theorem rational_pair (p : Nat.Primes) {f : RankComparison.Arrow A B} (g : Geometric A B f)
    (S : A.M.Sub i) (n : ℕ) :
    Joint A B p (trunc A p n S) (trunc B p n (f.app i S)) := by
  have r : Profiles A B := RankComparison.profile (RankComparison.natural g)
  rw [RankComparison.determined g (RankComparison.geometric r)]
  obtain ⟨u,m,t⟩ := mem_closure_iff_seq_limit.mp (RankComparison.dense A i S)
  choose w a using m
  have l : Tendsto (fun k => ev A (w k)) atTop (𝓝 S) := t.congr (fun k => (a k).symm)
  have h : Tendsto (fun k => ev B (w k)) atTop (𝓝 (cmp r i S)) :=
    (((cmp_iso r i).continuous.tendsto S).comp l).congr (fun k => cmp_ev r (w k))
  exact ⟨fun k => ⟨.seed n (w k),.seed _ _⟩,
    ((lipschitz A p n).continuous.tendsto S).comp l,
    ((lipschitz B p n).continuous.tendsto (cmp r i S)).comp h⟩

theorem image_pair (p : Nat.Primes) {f : RankComparison.Arrow A B} (g : Geometric A B f)
    (t : Matrix j i ℤ) (S : A.M.Sub i) :
    Relates A B p ((A.realize p S).map t) ((B.realize p (f.app i S)).map t) := by
  intro n
  rw [image_tube, image_tube]
  exact (rational_pair p g S n).image t n

theorem self_geometric (A : ArithmeticGaussianGeometry) :
    Geometric A A (RankComparison.arrow (A := A) (B := A) (fun _ => rfl)) :=
  RankComparison.geometric _

def on_image (A : ArithmeticGaussianGeometry) (p : Nat.Primes)
    (t : Matrix j i ℤ) (S : A.M.Sub i) : Window A p j :=
  ⟨(A.realize p S).map t, (place A p).map_mem_C _ _ (A.isPure_and_localRank_eq_rank p S).1.1,
    fun n => (image_pair p (self_geometric A) t S n).near⟩

theorem carries (e : Agree A B p) {f : RankComparison.Arrow A B} (g : Geometric A B f)
    {v : Window A p j ≃o Window B p j} (l : Extends v)
    (t : Matrix j i ℤ) (S : A.M.Sub i) :
    v (on_image A p t S) = on_image B p t (f.app i S) :=
  single_partner e (related e l _) (image_pair p g t S)

/-- Presentations may use different variables, matrices and inputs at each depth. -/
def Presented (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (X : (place A p).Sub j) :=
  X ∈ (place A p).C j ∧ ∀ n : ℕ, ∃ (k : Type) (_ : Fintype k)
    (t : Matrix j k ℤ) (S : A.M.Sub k),
    (A.realize p S).map t = (place A p).subInProof n X

/-- A presentation of a source thickening transfers literally, with the same integer matrix. -/
theorem carries_level (e : Agree A B p) {f : RankComparison.Arrow A B} (g : Geometric A B f)
    {v : Window A p j ≃o Window B p j} (l : Extends v) (U : Window A p j)
    (t : Matrix j i ℤ) (S : A.M.Sub i) (n : ℕ)
    (a : (A.realize p S).map t = (place A p).subInProof n U.val) :
    (B.realize p (f.app i S)).map t = (place B p).subInProof n (v U).val := by
  have b := related e l U n
  rw [← a] at b
  refine MarkedSystem.LocalCore.unique_limit (on_image B p t (f.app i S)).property.1
    ((place B p).L_le_C _ b.flip.near.lat) ?_
  intro m
  exact (image_pair p g t S m).unique e (b.thicken m)

theorem preserves (e : Agree A B p) {f : RankComparison.Arrow A B} (g : Geometric A B f)
    {v : Window A p j ≃o Window B p j} (l : Extends v)
    (U : Window A p j) (a : Presented A p U.val) : Presented B p (v U).val := by
  refine ⟨(v U).property.1,fun n => ?_⟩
  obtain ⟨k,ins,t,S,d⟩ := a.2 n
  exact ⟨k,ins,t,f.app k S,carries_level e g l U t S n d⟩

def include_presentation (h : Presented A p X) : Window A p i := by
  refine ⟨X,h.1,fun n => ?_⟩
  obtain ⟨_,_,t,S,r⟩ := h.2 n
  have a := (on_image A p t S).property.2 n
  change Near A p ((place A p).subInProof n ((A.realize p S).map t)) at a
  rwa [r, absorb le_rfl] at a

theorem presented_bound (h : Presented A p X) : X ≤ (place A p).o.pow i := by
  obtain ⟨_,_,t,S,r⟩ := h.2 0
  have b := (A.map_realize_le p t S).trans (A.isPure_and_localRank_eq_rank p _).1.2.1
  rw [r] at b
  exact le_sup_left.trans b

def outward : Script Unit :=
  ⟨.move (-1) (.base Unit), by simpa only [Int.cast_neg, Int.cast_one] using (Whole.move (-1) (Whole.base Unit))⟩

theorem strictly_larger (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :
    ¬ Presented A p (node A p outward).val := by
  intro h
  have b := SubalgebraIsFractionRingCondition.integral_identity_bound
    ((place A p).pow_mem Unit) (outward.val.lat A p) (presented_bound h)
  change outward.val.height A p ≤ (Word.base Unit).height A p at b
  simp [outward, Word.offset, Word.ground] at b
  exact one_pos.not_ge b

theorem one_place :
    Positive A B p ↔ (∃! f : RankComparison.Arrow A B, Geometric A B f) ∧
      ∀ i [Fintype i], ∃! v : Window A p i ≃o Window B p i, Extends v := by
  refine ⟨fun h => ⟨?_,recognition.mp h⟩,fun h => recognition.mpr h.2⟩
  have r : Profiles A B := RankComparison.rational (ranking_iff.mp (read_order.mp h))
  exact ⟨_, RankComparison.geometric r, fun _ g => RankComparison.determined g (RankComparison.geometric r)⟩

end HeightTest.FirstDepth
