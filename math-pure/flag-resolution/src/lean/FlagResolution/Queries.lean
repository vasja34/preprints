module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith

/-! # Normalized observations on three flags in a random finite-dimensional space -/

@[expose] public section
noncomputable section

namespace FlagResolution

open Module MeasureTheory

/-- Only different labels can occur together. In a triple C is written first. -/
inductive Query where
  | A (a : ℝ)
  | B (b : ℝ)
  | C (c : ℝ)
  | AB (a b : ℝ)
  | CA (c a : ℝ)
  | CB (c b : ℝ)
  | T (c a b : ℝ)
  deriving DecidableEq

def Query.onSet (s : Set ℝ) : Query → Prop
  | .A a | .B a | .C a => a ∈ s
  | .AB a b | .CA a b | .CB a b => a ∈ s ∧ b ∈ s
  | .T c a b => c ∈ s ∧ a ∈ s ∧ b ∈ s

def pair (q : ℝ → ℝ) (a b : ℝ) :=
  if a+b < 0 then q a + q b - 1 else 0

def inside (c a b : ℝ) := c+a < 0 ∧ c+b < 0 ∧ a+b < 0

instance (c a b : ℝ) : Decidable (inside c a b) := by unfold inside; infer_instance

/-- Raw signed formula. Its use as a probability target needs a suitable q. -/
def flat (q : ℝ → ℝ) : Query → ℝ
  | .A a | .B a | .C a => q a
  | .AB a b | .CA a b | .CB a b => pair q a b
  | .T c a b => if inside c a b then q c + q a + q b - 2 + q (-(c+a+b)) else 0

/-- Least possible ranks at a fixed dimension, expressed in fractions. -/
def clipped (q : ℝ → ℝ) : Query → ℝ
  | .A a | .B a | .C a => q a
  | .AB a b | .CA a b | .CB a b => max (q a + q b - 1) 0
  | .T c a b => max (q c + q a + q b - 2) 0

/-- A score equal to the cut belongs to the subspace. The local condition and
    the two endpoints specify the convention even at jumps of multiplicity > 1. -/
structure Flag (K V : Type) [Field K] [AddCommGroup V] [Module K V] where
  atCut : ℝ → Submodule K V
  desc : Antitone atCut
  full : ∃ a, atCut a = ⊤
  empty : ∃ a, atCut a = ⊥
  left : ∀ a, ∃ b < a, atCut b = atCut a

structure Draw where
  K : Type
  V : Type
  [field : Field K]
  [group : AddCommGroup V]
  [space : Module K V]
  [finite : FiniteDimensional K V]
  pos : 0 < finrank K V
  A : Flag K V
  B : Flag K V
  C : Flag K V

attribute [instance] Draw.field Draw.group Draw.space Draw.finite

namespace Draw
/-- A prescribed field fixes the type and its operations together. -/
def scalars (w : Draw) : (K : Type) × Field K := ⟨w.K,w.field⟩

def dim (w : Draw) := finrank w.K w.V

def cut (w : Draw) : Query → Submodule w.K w.V
  | .A a => w.A.atCut a
  | .B b => w.B.atCut b
  | .C c => w.C.atCut c
  | .AB a b => w.A.atCut a ⊓ w.B.atCut b
  | .CA c a => w.C.atCut c ⊓ w.A.atCut a
  | .CB c b => w.C.atCut c ⊓ w.B.atCut b
  | .T c a b => w.C.atCut c ⊓ (w.A.atCut a ⊓ w.B.atCut b)

def count (w : Draw) (i : Query) : ℤ := finrank w.K (w.cut i)

def read (w : Draw) (i : Query) := (w.count i : ℝ) / w.dim

theorem dim_pos (w : Draw) : (0:ℝ) < w.dim := by exact_mod_cast w.pos

theorem count_bounds (w : Draw) (i : Query) : 0 ≤ w.count i ∧ w.count i ≤ (w.dim : ℤ) := by
  unfold count dim
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast (w.cut i).finrank_le⟩

theorem bounded (w : Draw) (i : Query) : w.read i ∈ Set.Icc (0:ℝ) 1 := by
  unfold read
  obtain ⟨l,u⟩ := w.count_bounds i
  refine ⟨div_nonneg (by exact_mod_cast l) w.dim_pos.le, (div_le_iff₀ w.dim_pos).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast u

end Draw

/-- One probability space for the whole experiment, including the choice of field. -/
structure Law where
  Ω : Type
  [events : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  run : Ω → Draw
  size : Measurable (fun w => (run w).dim)
  records : ∀ i, Integrable (fun w => (run w).read i) μ

attribute [instance] Law.events Law.prob

namespace Law

def mean (P : Law) (i : Query) := ∫ w, (P.run w).read i ∂P.μ
def invDim (P : Law) := ∫ w, (1:ℝ)/(P.run w).dim ∂P.μ
def tail (P : Law) (d : ℕ) := P.μ.real {w | d ≤ (P.run w).dim}
def capped (P : Law) (D : ℕ) := ∀ᵐ w ∂P.μ, (P.run w).dim ≤ D
def matchesOn (P : Law) (F : Query → ℝ) (s : Set ℝ) :=
  ∀ i, i.onSet s → P.mean i = F i
def within (P : Law) (F : Query → ℝ) (δ : ℝ) := ∀ i, |P.mean i - F i| ≤ δ

theorem inv_integrable (P : Law) : Integrable (fun w => (1:ℝ)/(P.run w).dim) P.μ := by
  apply Integrable.mono' (integrable_const (1:ℝ))
    (measurable_const.div (measurable_of_countable (f := fun d : ℕ => (d:ℝ)) |>.comp P.size)).aestronglyMeasurable
  filter_upwards with w
  have h : (1:ℝ) ≤ (P.run w).dim :=
    by exact_mod_cast Nat.succ_le_of_lt (P.run w).pos
  change ‖(1:ℝ)/(P.run w).dim‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1:ℝ)/(P.run w).dim)]
  exact (div_le_iff₀ (P.run w).dim_pos).mpr (by simpa using h)

end Law
end FlagResolution
