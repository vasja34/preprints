module

public import UnaryHeights.Observations.Scale

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions CoveredGeometry Filter Topology
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i k : Type} [Fintype i] [Fintype k]

theorem action_tube (g : renamingGroup MixedAlphabetIndex) {Z : (place A p).Sub i}
    (z : Z ∈ (place A p).C i) (s : ℝ) :
    (A.localAct p).app g ((place A p).subInProof s Z) =
      (place A p).subInProof s ((A.localAct p).app g Z) := by
  unfold subInProof
  rw [(A.localAct p).sup g Z z _ ((place A p).scale_mem_C s _ h_ss_identity_mem),
    (A.localAct p).scale g s _ h_ss_identity_mem,(A.localAct p).o]

theorem Word.translate (g : renamingGroup MixedAlphabetIndex) (e : Word i) :
    ∃ w : Word i, ∀ (A : ArithmeticGaussianGeometry) (p : Nat.Primes), w.run A p = (A.localAct p).app g (e.run A p) := by
  induction e with
  | base j => exact ⟨.base j, fun A p => ((A.localAct p).o g j).symm⟩
  | seed n e =>
    obtain ⟨w,h⟩ := RankComparison.move g e
    refine ⟨.seed n w,fun A p => ?_⟩
    simp only [Word.run, trunc, h, action_tube g (Modify.cl A p _), A.localAct_realize]
  | move r x a =>
    obtain ⟨w,h⟩ := a
    refine ⟨.move r w,fun A p => ?_⟩
    simp only [Word.run,h,(A.localAct p).scale g _ _ (x.marked A p)]
  | add t x y a b =>
    obtain ⟨w,h⟩ := a
    obtain ⟨v,l⟩ := b
    refine ⟨.add t w v,fun A p => ?_⟩
    simp only [Word.run,h,l,(A.localAct p).sup g _ ((place A p).map_mem_C t _ (x.marked A p)) _
      (y.marked A p),(A.localAct p).map g t _ (x.marked A p)]
  | cut t x y a b =>
    obtain ⟨w,h⟩ := a
    obtain ⟨v,l⟩ := b
    refine ⟨.cut t w v,fun A p => ?_⟩
    simp only [Word.run,h,l,(A.localAct p).inf_comap g t _ (x.marked A p) _ (y.marked A p)]

theorem Both.action {X : (place A p).Sub i} {Y : (place B p).Sub i}
    (h : Both A B p X Y) (g : renamingGroup MixedAlphabetIndex) :
    Both A B p ((A.localAct p).app g X) ((B.localAct p).app g Y) := by
  obtain ⟨u,a,b⟩ := h.approx
  choose w eq using fun n => (u n).translate g
  apply Both.of_words w
  · simp only [eq]
    exact Both.transport _ (fun x y => (A.localAct p).rel g _ x _ y) h.lat
      (fun n => (u n).marked A p) a
  · simp only [eq]
    exact Both.transport _ (fun x y => (B.localAct p).rel g _ x _ y) h.flip.lat
      (fun n => (u n).marked B p) b

end HeightTest
