module

public import UnaryHeights.Finite.Presented

@[expose] public section

noncomputable section
namespace BeyondFixedMarks.Local
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison Filter Topology HeightTest HeightTest.FirstDepth
open scoped ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory

variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i j : Type} [Fintype i] [Fintype j]
  {X Y : (place A p).Sub i}

def undo (p : Nat.Primes) (U : Presentation i) : ℕ → Presentation i
  | 0 => U
  | k+1 => undo p (U.divide p) k

theorem undo_eq (a : X ∈ (place A p).C i) (h : X ≤ (place A p).o.pow i)
    (k : ℕ) (U : Presentation i) (e : U.value A p = (place A p).scale k X) :
    (undo p U k).value A p = X := by
  induction k generalizing U with
  | zero => rw [undo,e,Nat.cast_zero,s_identity a]
  | succ k ih =>
    let T := place A p
    apply ih (U.divide p)
    have b : T.scale k X ≤ T.o.pow i := (T.scale_le _ (Nat.cast_nonneg k) X a).trans h
    have c := T.scale_mem_C k X a
    have d : T.scale 1 ((U.divide p).value A p) = T.scale 1 (T.scale k X) := by
      rw [Presentation.divided,e,Nat.cast_succ,add_comm (k : ℝ),
        ClosedSubmoduleSystem.single_eq_mul _ _ a,
        inf_eq_left.mpr ((monotone_in_proof 1 c h_ss_identity_mem).mpr b)]
    exact le_antisymm ((monotone_in_proof 1 ((U.divide p).closed A p) c).mp d.le)
      ((monotone_in_proof 1 c ((U.divide p).closed A p)).mp d.ge)

def cap (x : Script i) : Script i := by
  classical
  exact ⟨.cut 1 x.val (.base i),.cut 1 x.property (.base i)⟩

theorem cap_eq (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (x : Script i) :
    valAt A p (cap x) = valAt A p x ⊓ (place A p).o.pow i := by
  classical
  simp only [valAt,cap,Word.run,Sub.comap_one]

def project (p : Nat.Primes) (x : Script i) : Presentation i :=
  undo p ((cap x).property.normalize p _ (Nat.le_ceil _)).choose ⌈(cap x).val.width⌉₊

theorem project_eq (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (x : Script i) :
    (project p x).value A p = valAt A p x ⊓ (place A p).o.pow i := by
  rw [← cap_eq]
  exact undo_eq ((cap x).val.marked A p) (by change valAt A p (cap x) ≤ _; rw [cap_eq]; exact inf_le_right)
    _ _ (((cap x).property.normalize p _ (Nat.le_ceil _)).choose_spec A)

abbrev floorAt (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (i : Type) [Fintype i] (n : ℕ) :=
  (place A p).scale n ((place A p).o.pow i)

abbrev tube (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (n : ℕ) (Z : (place A p).Sub i) :=
  (place A p).subInProof n Z

def test (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (n : ℕ) (U : Presentation i) :=
  tube A p n (U.value A p)

def raised (p : Nat.Primes) (n : ℕ) (U : Presentation i) : Presentation i := by
  classical
  exact Presentation.join 1 U (Presentation.shifted p n (RankComparison.full i))

theorem raised_eq (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (n : ℕ) (U : Presentation i) :
    (raised p n U).value A p = test A p n U := by
  classical
  rw [raised,Presentation.value_join,matrix_eq_s,Presentation.unit]
  rfl

def as_word (n : ℕ) (U : Presentation i) : Script i :=
  ⟨.add U.out (.seed n U.term) (floorWord i n).val,
    .add U.out (.seed n U.term) (floorWord i n).property⟩

theorem word_eq (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (n : ℕ) (U : Presentation i) :
    valAt A p (as_word n U) = test A p n U := by
  rw [test,tube,Presentation.value,image_tube]
  simp only [valAt,as_word,floorWord,Word.run,Rat.cast_natCast]
  rfl

theorem exact_test (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (n : ℕ) (U : Presentation i) :
    Presented A p (test A p n U) := by
  rw [← raised_eq]
  let V := raised p n U
  refine ⟨V.closed A p,fun m => ?_⟩
  let H := raised p m V
  exact ⟨H.vars,H.fin,H.out,ev A H.term,raised_eq A p m V⟩

theorem test_lattice (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (n : ℕ) (U : Presentation i) :
    test A p n U ∈ (place A p).L i := isom_mem _ (U.closed _ _)

theorem base_range (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (n : ℕ) (U : Presentation i) :
    floorAt A p i n ≤ test A p n U ∧ test A p n U ≤ (place A p).o.pow i :=
  ⟨le_sup_right, (raised_eq A p n U) ▸ (raised p n U).bounded A p⟩

theorem named_iff (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (n : ℕ) (Z : (place A p).Sub i) :
    (∃ U : Presentation i, test A p n U = Z) ↔
      floorAt A p i n ≤ Z ∧ Z ≤ (place A p).o.pow i ∧ ∃ x : Script i, valAt A p x = Z := by
  constructor
  · rintro ⟨U,rfl⟩
    exact ⟨(base_range A p n U).1,(base_range A p n U).2,as_word n U,word_eq A p n U⟩
  · rintro ⟨lo,hi,x,rfl⟩
    exact ⟨project p x,by
      rw [test,project_eq,inf_eq_left.mpr hi]
      exact sup_eq_left.mpr lo⟩

end BeyondFixedMarks.Local
