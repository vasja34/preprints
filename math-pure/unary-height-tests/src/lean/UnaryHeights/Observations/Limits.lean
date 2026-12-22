module

public import UnaryHeights.Observations.Rank
public import UnaryHeights.Rebuilding.Core

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions CoveredGeometry Filter Topology
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i k : Type} [Fintype i] [Fintype k]

def Both (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) {i} [Fintype i]
    (X : (place A p).Sub i) (Y : (place B p).Sub i) :=
  (X,Y) ∈ closure (Set.range fun x : Word i => (x.run A p,x.run B p))

namespace Both
variable {X X' : (place A p).Sub i} {Y Y' : (place B p).Sub i}

theorem words (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) (e : Word i) :
    Both A B p (e.run A p) (e.run B p) := subset_closure (Set.mem_range_self e)

theorem approx (h : Both A B p X Y) :
    ∃ u : ℕ → Word i, Tendsto (fun n => (u n).run A p) atTop (𝓝 X) ∧
      Tendsto (fun n => (u n).run B p) atTop (𝓝 Y) := by
  obtain ⟨v,m,t⟩ := mem_closure_iff_seq_limit.mp h
  choose w e using m
  exact ⟨w,t.fst_nhds.congr (fun n => (congrArg Prod.fst (e n)).symm),
    t.snd_nhds.congr (fun n => (congrArg Prod.snd (e n)).symm)⟩

theorem lim {s : ℕ → (place A p).Sub i} {t : ℕ → (place B p).Sub i}
    (m : ∀ n, Both A B p (s n) (t n)) (x : Tendsto s atTop (𝓝 X))
    (y : Tendsto t atTop (𝓝 Y)) : Both A B p X Y :=
  isClosed_closure.mem_of_tendsto (x.prodMk_nhds y) (Eventually.of_forall m)

theorem of_words (s : ℕ → Word i) (x : Tendsto (fun n => (s n).run A p) atTop (𝓝 X))
    (y : Tendsto (fun n => (s n).run B p) atTop (𝓝 Y)) : Both A B p X Y :=
  lim (fun n => words _ _ _ (s n)) x y

theorem flip (h : Both A B p X Y) : Both B A p Y X := by
  obtain ⟨w,x,y⟩ := h.approx
  exact of_words w y x

theorem lat (h : Both A B p X Y) : X ∈ (place A p).L i := by
  obtain ⟨w,x,_⟩ := h.approx
  exact (place A p).closed _ _ (fun n => (w n).lat A p) (EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mp x)

theorem rel (e : Equal A B p) (h : Both A B p X Y) (k : Both A B p X' Y') :
    (place A p).rel X X' = (place B p).rel Y Y' := by
  obtain ⟨w,x,y⟩ := h.approx
  obtain ⟨v,r,s⟩ := k.approx
  exact tendsto_nhds_unique (EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_rel x r)
    ((EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_rel y s).congr (fun n => (e.rel _ _).symm))

theorem dist (e : Equal A B p) (h : Both A B p X Y) (k : Both A B p X' Y') :
    edist X X' = edist Y Y' := by
  rw [EMetricSpaceEqOfEdistEqZeroTheory.edist_eq_rel,EMetricSpaceEqOfEdistEqZeroTheory.edist_eq_rel,h.rel e k,k.rel e h]

theorem complete (e : Equal A B p) {s : ℕ → (place A p).Sub i}
    (m : ∀ n, ∃ y, Both A B p (s n) y) (x : Tendsto s atTop (𝓝 X)) :
    ∃ Y, Both A B p X Y := by
  choose t h using m
  have c : CauchySeq t := by
    apply EMetric.cauchySeq_iff.mpr
    intro ε u
    obtain ⟨k,g⟩ := EMetric.cauchySeq_iff.mp x.cauchySeq ε u
    exact ⟨k,fun a ha b hb => ((h a).dist e (h b)).symm.trans_lt (g a ha b hb)⟩
  obtain ⟨Y,y⟩ := cauchySeq_tendsto_of_complete c
  exact ⟨Y,lim h x y⟩
end Both

end HeightTest
