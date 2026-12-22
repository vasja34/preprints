module

public import UnaryHeights.Observations.Total

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions CoveredGeometry Filter Topology
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i k : Type} [Fintype i] [Fintype k]

theorem MatchAt.ev (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) (t : Form i) :
    MatchAt A B p (A.realize p (RankComparison.ev A t)) (B.realize p (RankComparison.ev B t)) :=
  ⟨Modify.cl A p _,Modify.cl B p _,fun n => Both.words A B p (.seed n t)⟩

theorem unit_pair (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) :
    MatchAt A B p (place A p).o (place B p).o := by
  simpa only [Sub.n_identity] using (Both.base A B p Unit).pair

theorem Equal.read (e : Equal A B p) (q : RankComparison.Probe) :
    RankComparison.read A p q = RankComparison.read B p q := by
  unfold RankComparison.read IntegralRealization.localRank
  have top (C : ArithmeticGaussianGeometry) : C.realize p (⊤ : C.M.Sub Unit) = (place C p).o.pow Unit :=
    (C.specializationData p).realize_top C.mass
  rw [top A,top B]
  exact congrArg ENNReal.toReal (((MatchAt.ev A B p q.term).map (IntegralRealization.sndZ q.vars Unit)).rel e
    ((Both.base A B p Unit).pair.scale 1))

theorem spectrum (e : ∀ p, Equal A B p) : Spectrum A B := by
  intro p q r
  rw [Equal.read (e p) q,Equal.read (e p) r]
  exact id

theorem Word.natural (d : CoveredGeometry.Data A B) (p : Nat.Primes) (x : Word i) :
    (d.j p).j (x.run A p) = x.run B p := by
  induction x with
  | base j => exact (d.respects p).power j
  | seed n t =>
    simp only [Word.run,trunc,(d.respects p).tube n (Modify.cl A p _),d.point,
      on_terms d.globalLaw.1.1.1]
  | move r x h =>
    simp only [Word.run,(d.respects p).scale _ (x.marked A p),h]
  | add t x y h l =>
    simp only [Word.run,(d.j p).add ((place A p).map_mem_C t _ (x.marked A p)) (y.marked A p),
      (d.j p).image t (x.marked A p),h,l]
  | cut t x y h l =>
    simp only [Word.run,(d.j p).pull t (x.marked A p) (y.marked A p),h,l]

theorem necessary (d : CoveredGeometry.Data A B) (p : Nat.Primes) : Equal A B p := by
  intro j _ x
  have a := (d.j p).rel (x.marked A p) h_ss_identity_mem
  have b := (d.j p).rel h_ss_identity_mem (x.marked A p)
  rw [x.natural d p,(d.respects p).power] at a b
  exact congrArg₂ (· - ·) (congrArg ENNReal.toReal a.symm) (congrArg ENNReal.toReal b.symm)

end HeightTest
