module

public import SmithLayers.PlanRows

@[expose] public section

noncomputable section
namespace SmithLayers.Observer
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open SmithLayers.Measure
open scoped ENNReal

open Filter Topology
variable {D : Data} (h : Arithmetic D) (p : Nat.Primes) {I J L : Type}
  [Fintype I] [Fintype J] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq L]

theorem decay (X : Input D J) (fin : full D p X.out X.mark ≠ ∞) (law : Arithmetic D) :
    Tendsto (loss p X) atTop (𝓝 0) := by
  rw [total_loss law] at fin
  have s := ENNReal.tendsto_ofReal (ENNReal.summable_toReal fin).tendsto_atTop_zero
  have b (i : ℕ) : loss p X i ≠ ∞ :=
    ne_top_of_le_ne_top (dim_finite D.q.M (hull X)) tsub_le_self
  simpa only [ENNReal.ofReal_toReal (b _), ENNReal.ofReal_zero] using s

/-- Exact observations can be recovered from all strict rational cuts. -/
theorem thresholds {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    a = b ↔ ∀ q : ℚ, (q : ℝ) < a.toReal ↔ (q : ℝ) < b.toReal := by
  constructor
  · rintro rfl q; rfl
  intro e
  rcases lt_trichotomy a.toReal b.toReal with g|g|g
  · obtain ⟨q,x,y⟩ := exists_rat_btwn g
    exact (lt_asymm x ((e q).mpr y)).elim
  · rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,g]
  · obtain ⟨q,x,y⟩ := exists_rat_btwn g
    exact (lt_asymm x ((e q).mp y)).elim

def embed (t : Matrix J I ℤ) := Matrix.fromRows (1 : Matrix I I ℤ) t

omit [DecidableEq J] in
theorem embed_split (t : Matrix J I ℤ) : Retracts (embed t) := by
  refine ⟨Matrix.fromCols 1 0, ?_⟩
  rw [embed,Matrix.fromCols_mul_fromRows]
  simp

omit [DecidableEq I] [DecidableEq J] in
theorem image_bound {K : Type} [Field K] (M : FiniteMassSubmoduleSystem.{0} K)
    (t : Matrix J I K) (S T : M.Sub I) :
    dim M (S.map t) ≤ M.rel S T + dim M (T.map t) := by
  rw [dim,dim,image_rel,image_rel]
  exact M.rel_bound_trans S T _

include h in
theorem projections (t : Matrix J I ℤ) (S : D.q.M.Sub I) :
    reading D p (last I J) (S.map (intMatrixCast ℚ (embed t))) = reading D p t S := by
  rw [reading,reading,red_split h p (embed_split t),Sub.h_identity,← cast_product,
    last,embed,Matrix.fromCols_mul_fromRows,Matrix.zero_mul,Matrix.one_mul,zero_add]

/-- A proposed correspondence. The language consists entirely of
rational operations, with no local image or rank test among its laws. -/
structure Strict (D E : Data) where
  app : ∀ {A : Type} [Fintype A], D.q.M.Sub A → E.q.M.Sub A
  size : ∀ {A : Type} [Fintype A] (S : D.q.M.Sub A), dim E.q.M (app S) = dim D.q.M S
  top : ∀ {A : Type} [Fintype A], app (⊤ : D.q.M.Sub A) = ⊤
  direct : ∀ {A B : Type} [Fintype A] [Fintype B] (S : D.q.M.Sub A) (T : D.q.M.Sub B),
    app (S.directSum T) = (app S).directSum (app T)
  image : ∀ {A B : Type} [Fintype A] [Fintype B] (t : Matrix B A ℤ) (S : D.q.M.Sub A),
    app (S.map (intMatrixCast ℚ t)) = (app S).map (intMatrixCast ℚ t)
  solve : ∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (S : D.q.M.Sub A)
    (T : D.q.M.Sub B) (t : Matrix C A ℤ) (u : Matrix C B ℤ),
    app (equation D S T t u) = equation E (app S) (app T) t u

namespace Strict
variable {E : Data} (g : Arithmetic E) (f : Strict D E)

def push (X : Input D J) : Input E J := ⟨X.vars,X.out,f.app X.mark⟩

def agrees (p : Nat.Primes) : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] (t : Matrix B A ℤ) (S : D.q.M.Sub A),
    reading D p t S = reading E p t (f.app S)

def tests (p : Nat.Primes) : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (S : D.q.M.Sub (A ⊕ B)),
    reading D p (last A B) S ≤ reading E p (last A B) (f.app S)

include h g

omit [DecidableEq I] [DecidableEq J] in
theorem one_way (a : f.tests p) (t : Matrix J I ℤ) (S : D.q.M.Sub I) :
    reading D p t S ≤ reading E p t (f.app S) := by
  classical
  have z := a (S.map (intMatrixCast ℚ (embed t)))
  rw [f.image,projections h,projections g] at z
  exact z

theorem equivalent : f.agrees p ↔ f.tests p := by
  refine ⟨fun a _ _ _ _ _ S => (a _ S).le,?_⟩
  intro a A B _ _ t S
  classical
  apply le_antisymm (one_way h p g f a t S)
  have b := a (prepared D p (⊤ : D.q.M.Sub B) S t)
  have k := complementary_reading g p t (f.app S) ⊤ le_top
  rw [prepared,f.solve,f.top,← prepared] at b
  rw [f.size, ← complementary_reading h p t S ⊤ le_top] at k
  apply (ENNReal.add_le_add_iff_right (show reading D p (last B A)
    (prepared D p ⊤ S t) ≠ ∞ from dim_finite _ _)).mp
  exact (add_le_add le_rfl b).trans k.le
end Strict

end SmithLayers.Observer
