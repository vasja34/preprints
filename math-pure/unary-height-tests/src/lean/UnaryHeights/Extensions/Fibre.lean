module

public import UnaryHeights.Extensions.Rational

@[expose] public section

noncomputable section
namespace LocalExtensions
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore
open scoped ENNReal NNReal
set_option maxHeartbeats 1400000
open MinimalSystems
abbrev LocalFrame (A B : ArithmeticGaussianGeometry) (p) := Frame (place A p) (place B p).toCompleteMeasuredSubmoduleSystem

structure Preserves (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) (b : LocalFrame A B p) : Prop where
  into : ∀ {i} [Fintype i] {X : (place A p).Sub i}, X ∈ (place A p).C i → b.j X ∈ (place B p).C i
  unit : b.j (place A p).o = (place B p).o
  scale : ∀ s {i} [Fintype i] {X : (place A p).Sub i}, X ∈ (place A p).C i →
    b.j ((place A p).scale s X) = (place B p).scale s (b.j X)
  action : ∀ g {i} [Fintype i] {X : (place A p).Sub i}, X ∈ (place A p).C i →
    b.j ((A.localAct p).app g X) = (B.localAct p).app g (b.j X)

namespace Preserves
open scoped ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
open Filter Topology
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {b c : LocalFrame A B p}
  (h : Preserves A B p b) (k : Preserves A B p c)
  {i : Type} [Fintype i] {X Y : (place A p).Sub i}

theorem spec (A : ArithmeticGaussianGeometry) (w : Atlas A) (p : Nat.Primes) (m : Minimal A) :
    Preserves A (Modify.reduced A w) p (Modify.visible A w p m) where
  into := Modify.send_c A w p m
  unit := Modify.up_injective A w p (Modify.round A w p m ToOrderEmbeddingOfMapLEIffTheory.submodule_system_sub_mem)
  scale s _ _ _ x := Modify.scales A w p m s x
  action g _ _ _ x := Modify.moves A w p m g x

include h
theorem power (i : Type) [Fintype i] : b.j ((place A p).o.pow i) = (place B p).o.pow i :=
  (b.origin i).trans (congrArg (Sub.pow i) h.unit)

theorem tube (s : ℝ) (x : X ∈ (place A p).C i) :
    b.j ((place A p).subInProof s X) = (place B p).subInProof s (b.j X) := by
  rw [subInProof,subInProof,b.add x ((place A p).scale_mem_C _ _ h_ss_identity_mem),h.scale _ h_ss_identity_mem,h.power]

omit h in
theorem seq (f : LocalFrame A B p) (S : ℕ → (place A p).Sub i)
    (s : ∀ n, S n ∈ (place A p).L i) (x : X ∈ (place A p).L i)
    (d : Tendsto (fun n => (place A p).rel (S n) X + (place A p).rel X (S n)) atTop (𝓝 0)) :
    Tendsto (fun n => f.j (S n)) atTop (𝓝 (f.j X)) := by
  have a := fun n => (place A p).L_le_C _ (s n)
  have y := (place A p).L_le_C _ x
  exact EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mpr (d.congr' (Eventually.of_forall fun n =>
    congrArg₂ (· + ·) (f.rel (a n) y).symm (f.rel y (a n)).symm))

include k
theorem towers (x : X ∈ (place A p).C i)
    (e : ∀ n : ℕ, b.j ((place A p).subInProof n X) = c.j ((place A p).subInProof n X)) :
    b.j X = c.j X := by
  apply unique_limit (h.into x) (k.into x)
  intro n
  rw [← h.tube n x,← k.tube n x,e]

omit h k in
def equal (b c : LocalFrame A B p) (S : Sublattice ((place A p).Sub i)) (s : S ≤ (place A p).C i) :
    Sublattice ((place A p).Sub i) where
  carrier := {X | X ∈ S ∧ b.j X = c.j X}
  supClosed' := fun _ x _ y => ⟨S.sup_mem x.1 y.1, by
    rw [b.add (s x.1) (s y.1),c.add (s x.1) (s y.1),x.2,y.2]⟩
  infClosed' := fun _ x _ y => ⟨S.inf_mem x.1 y.1, by
    rw [b.meet (s x.1) (s y.1),c.meet (s x.1) (s y.1),x.2,y.2]⟩

end Preserves
end LocalExtensions
