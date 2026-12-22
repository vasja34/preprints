module

public import UnaryHeights.Finite.Adaptive
public import UnaryHeights.Finite.FirstDepth
public import UnaryHeights.Finite.Insertion
public import UnaryHeights.Finite.Marginals
public import UnaryHeights.Finite.Primitive
public import UnaryHeights.Finite.Presented
public import UnaryHeights.Observations.Canonical

@[expose] public section

/-! Can Yes-or-No Questions Recover an Arithmetic Geometry?
The comparison acts on submodule sorts. No correspondence of points is assumed. -/

noncomputable section
namespace HeightTest
open ArithmeticProofFramework RankComparison MinimalSystems CoveredGeometry
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i : Type} [Fintype i]

theorem reconstruction (m : Minimal A) (n : Minimal B) :
    code A ⊆ code B ↔ ∃! u, EquivalentAt (rebuild A) (rebuild B) u :=
  (full m n).symm

theorem original_pair (m : Minimal A) (n : Minimal B) (s : Balanced A) :
    (∃! u, EquivalentAt A B u) ↔ code A ⊆ code B ∧ Balanced B :=
  direct m n ((balance A).mpr s)

theorem covered_pair (m : Minimal A) (n : Minimal B) (a : Exhaustive A) (b : Exhaustive B) :
    (∃! u, EquivalentAt A B u) ↔ code A ⊆ code B :=
  internal ⟨complete m, a⟩ ⟨complete n, b⟩

/-- Compare all finite blocks, with a new list for each word. -/
def Blocks (A B : ArithmeticGaussianGeometry) :=
  ∀ p : Nat.Primes, ∀ {i : Type} [Fintype i] (x : Word i), ∀ k : ℕ, 0 < k →
    GridTransfer A B p (batch x) (radius (batch x)) k

theorem blocks : Blocks A B ↔ code A ⊆ code B := by
  constructor
  · intro h
    exact subset.mpr fun p _ _ x => all_meshes x (h p x)
  · intro e p _ _ _ _ _ v _ y
    exact e (show (p, question _ v.1 v.2) ∈ code A from y)

theorem finite_rejection (m : Minimal A) (n : Minimal B) :
    (¬ ∃ u, Embeds (rebuild A) (rebuild B) u) ↔
    ∃ (p : Nat.Primes) (i : Type) (_ : Fintype i) (x : Word i) (k : ℕ),
      0 < k ∧ ∃ v ∈ Grid.schedule (batch x) (radius (batch x)) k,
        0 < (question k v.1 v.2).height A p ∧ (question k v.1 v.2).height B p ≤ 0 := by
  rw [no_map m n, ← separate, ← blocks]
  unfold Blocks GridTransfer
  push Not
  rfl

theorem all_tables (h : code A ⊆ code B) (p : Nat.Primes) (n : ℕ) :
    Level.SameTable A B p n :=
  Level.table_of_transfer A B p n (lines.mpr (subset.mp h p))

theorem forward_only (p : Nat.Primes) (n : ℕ) :
    Level.Forward A B p n ↔ Level.SameLevel A B p n :=
  Level.unary_table.trans (Level.translation A B p n)

theorem adaptive_comparison (x : Word i) (b : ℕ)
    (g : Search.Preserved A B p b (-(radius (batch x) : ℚ)) (radius (batch x)) (batch x)) :
    let r := (2 * (radius (batch x) : ℝ)) / 2 ^ b;
    -((partners x).length : ℝ) * r ≤ x.height A p - x.height B p ∧
    x.height A p - x.height B p ≤ (Fintype.card i : ℝ) * r := by
  have m : heightSum A p (flag x ++ partners x) = heightSum B p (flag x ++ partners x) := by
    rw [total_append, total_append, flag_total, flag_total]
    exact constant_total A B p x
  have e := Search.adaptive (x := x) (F := flag x) (G := partners x) (fun C => flag_total C p x)
    m (Search.standard_bounds p (batch x)) g
  rw [Rat.cast_neg, Rat.cast_natCast, sub_neg_eq_add, ← two_mul, flag_count] at e
  exact e

theorem adaptive_level {n : ℕ} {x : Word i} (h : Level.Common n x) (b : ℕ)
    (g : Search.Preserved A B p b (-(n : ℚ)) 0 (Level.listAt n x)) :
    let r := (n : ℝ) / 2 ^ b;
    -((Level.supplement n x).length : ℝ) * r ≤ x.height A p - x.height B p ∧
    x.height A p - x.height B p ≤ (Fintype.card i : ℝ) * r := by
  obtain ⟨a,_,f⟩ := Level.narrow_spec h
  obtain ⟨d,_,m⟩ := Level.list_spec h
  have c : Search.Bounded A B p (-(n : ℚ)) 0 (Level.listAt n x) := by
    intro u v
    rw [Rat.cast_neg, Rat.cast_natCast, Rat.cast_zero]
    obtain ⟨left,right⟩ := Level.range (d u v) A p
    exact ⟨left,right,(Level.range (d u v) B p).1⟩
  have e := Search.adaptive (x := x) (F := Level.narrow n x) (G := Level.supplement n x)
    (fun C => f C p) (m A B p) c g
  rw [Rat.cast_neg, Rat.cast_natCast, Rat.cast_zero, sub_neg_eq_add, zero_add, a] at e
  exact e

theorem adaptive_rejection (m : Minimal A) (n : Minimal B) (L : List Unary)
    (b : ℕ) (l h : ℚ) (g : ¬ Search.Preserved A B p b l h L) :
    ¬ ∃ u, Embeds (rebuild A) (rebuild B) u := by
  unfold Search.Preserved at g
  obtain ⟨v,r⟩ := not_forall.mp g
  obtain ⟨w,y⟩ := not_imp.mp r
  have z := (Search.previously_yes A p b l h L v w).2
  rw [no_map m n, ← separate]
  exact fun e => y (e (show (p,Word.move v.2 v.1) ∈ code A from z))

end HeightTest

#print axioms HeightTest.finite_comparison
#print axioms HeightTest.adaptive_comparison
#print axioms HeightTest.Level.unary_table
#print axioms HeightTest.FirstDepth.comparison
#print axioms HeightTest.FirstDepth.exactly
#print axioms HeightTest.FirstDepth.one_place
#print axioms HeightTest.reconstruction
