module

public import UnaryHeights.Observations.Spectrum

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions CoveredGeometry Filter Topology
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i k : Type} [Fintype i] [Fintype k]

variable (m : MinimalSystems.Minimal A) (e : Equal A B p)
variable {X X' : (place A p).Sub i} {Y Y' : (place B p).Sub i}
variable {U : (place A p).Sub k} {V : (place B p).Sub k}

open Classical in
def send (m : MinimalSystems.Minimal A) (e : Equal A B p) (Z : (place A p).Sub i) : (place B p).Sub i :=
  if z : Z ∈ (place A p).C i then (total m e z).exists.choose else ⊥

theorem graph (x : X ∈ (place A p).C i) : MatchAt A B p X (send m e X) := by
  unfold send
  rw [dite_eq_left x]
  exact (total m e x).exists.choose_spec

theorem send_eq (h : MatchAt A B p X Y) : send m e X = Y :=
  (graph m e h.left).unique e h

def frame (m : MinimalSystems.Minimal A) (e : Equal A B p) : LocalFrame A B p where
  j := send m e
  zero j _ := send_eq m e (MatchAt.zero A B p j)
  add x y := send_eq m e ((graph m e x).sup (graph m e y))
  image t _ x := send_eq m e ((graph m e x).map t)
  pull t _ _ x y := send_eq m e (MatchAt.pull t (graph m e x) (graph m e y))
  rel x y := ((graph m e x).rel e (graph m e y)).symm

theorem preserves : Preserves A B p (frame m e) where
  into x := (graph m e x).right
  unit := send_eq m e (unit_pair A B p)
  scale s _ _ _ x := send_eq m e ((graph m e x).scale s)
  action g _ _ _ x := send_eq m e ((graph m e x).action g)

def assemble (m : MinimalSystems.Minimal A) (a : Entire B) (E : ∀ p, Equal A B p) : Data A B :=
  let z := ((global_iff m.1.2.1 a).mp (spectrum E)).exists
  { z := z.choose
    globalLaw := z.choose_spec
    j := fun l => frame m (E l)
    respects := fun l => preserves m (E l)
    point := fun l _ _ S => send_eq m (E l) (MatchAt.point l z.choose_spec.1.1 S)
    lat := fun l _ _ _ x => (graph m (E l) ((place A l).L_le_C _ x)).lat (E l) x }

theorem onto (n : MinimalSystems.Minimal B) (E : ∀ p, Equal A B p) :
    (assemble m n.1.2.1 E).Full := by
  intro l j _ Z z
  obtain ⟨W,h,-⟩ := total n (Equal.flip (E l)) z
  exact ⟨W,h.right,send_eq m (E l) h.flip⟩

end HeightTest
