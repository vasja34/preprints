module

public import UnaryHeights.Finite.FirstDepth

@[expose] public section

/-! Approximation at one prime uses the same integral words on both sides. -/

noncomputable section
namespace HeightTest.FirstDepth
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison Filter Topology
open scoped ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory

variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i j : Type} [Fintype i] [Fintype j]
  {X X' : (place A p).Sub i} {Y Y' : (place B p).Sub i}

abbrev Script (i : Type) [Fintype i] := {x : Word i // Whole x}

abbrev valAt (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (x : Script i) := x.val.run A p

def Near (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (X : (place A p).Sub i) : Prop :=
  ∃ u : ℕ → Script i, Tendsto (fun n => valAt A p (u n)) atTop (𝓝 X)

def Joint (A B : ArithmeticGaussianGeometry) (p : Nat.Primes)
    (X : (place A p).Sub i) (Y : (place B p).Sub i) : Prop :=
  ∃ u : ℕ → Script i, Tendsto (fun n => valAt A p (u n)) atTop (𝓝 X) ∧
    Tendsto (fun n => valAt B p (u n)) atTop (𝓝 Y)

theorem Agree.flip (e : Agree A B p) : Agree B A p := fun x h => (e x h).symm

theorem Agree.rel (e : Agree A B p) (x y : Script i) :
    (place A p).rel (valAt A p x) (valAt A p y) =
      (place B p).rel (valAt B p x) (valAt B p y) := by
  classical
  apply (ENNReal.toReal_eq_toReal_iff' (rel_distinct_s_membership (x.val.lat A p) (y.val.lat A p))
    (rel_distinct_s_membership (x.val.lat B p) (y.val.lat B p))).mp
  rw [rel_identity_unit_translation (x.val.lat A p) (y.val.lat A p),
    rel_identity_unit_translation (x.val.lat B p) (y.val.lat B p)]
  have u := e (.add 1 x.val y.val) (.add 1 x.property y.property)
  unfold Word.height at u
  rw [Word.run, Word.run, matrix_eq_s, matrix_eq_s] at u
  exact congrArg₂ (· - ·) u (e y.val y.property)

theorem Joint.flip (h : Joint A B p X Y) : Joint B A p Y X := by
  obtain ⟨u, a, b⟩ := h
  exact ⟨u,b,a⟩

theorem Joint.near (h : Joint A B p X Y) : Near A p X := by
  obtain ⟨u, a, _⟩ := h
  exact ⟨u,a⟩

theorem Near.lat (h : Near A p X) : X ∈ (place A p).L i := by
  obtain ⟨u, a⟩ := h
  exact (place A p).closed _ _ (fun n => (u n).val.lat A p)
    (EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mp a)

theorem Near.other (h : Near A p X) (e : Agree A B p) : ∃ Y, Joint A B p X Y := by
  obtain ⟨u,a⟩ := h
  have d (m n : ℕ) : edist (valAt A p (u m)) (valAt A p (u n)) =
      edist (valAt B p (u m)) (valAt B p (u n)) := by
    rw [EMetricSpaceEqOfEdistEqZeroTheory.edist_eq_rel,
      EMetricSpaceEqOfEdistEqZeroTheory.edist_eq_rel,e.rel,e.rel]
  have c : CauchySeq (fun n => valAt B p (u n)) := by
    apply EMetric.cauchySeq_iff.mpr
    intro ε v
    obtain ⟨k,g⟩ := EMetric.cauchySeq_iff.mp a.cauchySeq ε v
    exact ⟨k,fun m hm n hn => (d m n).symm.trans_lt (g m hm n hn)⟩
  obtain ⟨Z,b⟩ := cauchySeq_tendsto_of_complete c
  exact ⟨Z,u,a,b⟩

theorem Joint.rel (h : Joint A B p X Y) (e : Agree A B p) (k : Joint A B p X' Y') :
    (place A p).rel X X' = (place B p).rel Y Y' := by
  obtain ⟨u,a,b⟩ := h
  obtain ⟨v,c,d⟩ := k
  exact tendsto_nhds_unique (EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_rel a c)
    ((EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_rel b d).congr (fun n => (e.rel _ _).symm))

theorem Joint.unique (h : Joint A B p X Y) (e : Agree A B p) (k : Joint A B p X Y') :
    Y = Y' := by
  have z := (place A p).rel_eq_zero_of_le (le_refl X)
  exact le_antisymm ((place B p).strict ((h.rel e k).symm.trans z))
    ((place B p).strict ((k.rel e h).symm.trans z))

def floorWord (i : Type) [Fintype i] (n : ℕ) : Script i :=
  ⟨.move n (.base i), by simpa only [Int.cast_natCast] using Whole.move (n : ℤ) (.base i)⟩

theorem Joint.script (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) (x : Script i) :
    Joint A B p (valAt A p x) (valAt B p x) :=
  ⟨fun _ => x, tendsto_const_nhds, tendsto_const_nhds⟩

theorem Joint.image (h : Joint A B p X Y) (t : Matrix j i ℤ) (n : ℕ) :
    Joint A B p (X.map t ⊔ (place A p).scale n ((place A p).o.pow j))
      (Y.map t ⊔ (place B p).scale n ((place B p).o.pow j)) := by
  obtain ⟨u,a,b⟩ := h
  refine ⟨fun r => ⟨.add t (u r).val (floorWord j n).val,
    .add t (u r).property (floorWord j n).property⟩, ?_, ?_⟩
  · simp only [valAt, floorWord, Word.run, Rat.cast_natCast]
    exact Both.sup_lim (EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_matrix t a) tendsto_const_nhds
  · simp only [valAt, floorWord, Word.run, Rat.cast_natCast]
    exact Both.sup_lim (EMetricSpaceEqOfEdistEqZeroTheory.tendsto_gt_matrix t b) tendsto_const_nhds

theorem Joint.thicken (h : Joint A B p X Y) (n : ℕ) :
    Joint A B p ((place A p).subInProof n X) ((place B p).subInProof n Y) := by
  classical
  simpa only [subInProof, matrix_eq_s] using h.image (1 : Matrix i i ℤ) n

abbrev Window (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (i : Type) [Fintype i] :=
  {X : (place A p).Sub i // X ∈ (place A p).C i ∧ ∀ n : ℕ, Near A p ((place A p).subInProof n X)}


def Relates (A B : ArithmeticGaussianGeometry) (p : Nat.Primes)
    (X : (place A p).Sub i) (Y : (place B p).Sub i) :=
  ∀ n : ℕ, Joint A B p ((place A p).subInProof n X) ((place B p).subInProof n Y)

def node (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (x : Script i) : Window A p i :=
  ⟨valAt A p x, x.val.marked A p, fun n => ((Joint.script A A p x).thicken n).near⟩

theorem other (e : Agree A B p) (U : Window A p i) :
    ∃ V : Window B p i, Relates A B p U.val V.val := by
  choose R h using fun n => (U.property.2 n).other e
  have d (n : ℕ) : R n = (place B p).subInProof n (R (n+1)) := by
    have v := (h (n+1)).thicken n
    rw [absorb (by exact_mod_cast Nat.le_succ n : (n : ℝ) ≤ ↑(n+1 : ℕ))] at v
    exact (h n).unique e v
  obtain ⟨Z,z,t⟩ := (place B p).limit R (fun n => (h n).flip.near.lat) d
  have a : Relates A B p U.val Z := by
    intro n
    unfold subInProof
    rw [t n]
    exact h n
  exact ⟨⟨Z,z,fun n => (a n).flip.near⟩,a⟩

end HeightTest.FirstDepth
