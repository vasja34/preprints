module

public import SmithLayers.SmithLengths

@[expose] public section

noncomputable section
namespace SmithLayers.Measure
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open scoped ENNReal

variable {R : Type} [CommRing R] {I : Type} [Fintype I] [DecidableEq I]

/-- The second column is a multiple of the first one, with zero quotient
row. On one coordinate the choice q = p is rationally injective and
fails to split integrally. -/
def badColumn (I : Type) [Fintype I] [DecidableEq I] (q : R) :=
  slope I (0 : R) * mulId I q

def badPair (I : Type) [Fintype I] [DecidableEq I] (q : R) :=
  Matrix.fromCols (slope I (0 : R)) (badColumn I q)

theorem bad_cast (R : Type) [CommRing R] (q : ℤ) :
    intMatrixCast R (badPair I q) = badPair I (q : R) := by
  rw [badPair, badColumn, cast_cols, cast_product, slope_cast, Int.cast_zero, cast_scalar_identity]
  rfl

theorem bad_size (L : MeasuredSubmoduleSystem.{0} R) (T H : L.Sub I) (q : R) :
    L.rel (((⊥ : L.Sub I).directSum T).map (badPair I q)) (H.directSum H) =
      L.rel T (H.comap (mulId I q)) := by
  rw [badPair,badColumn,map_sum,Sub.sub_eq_bot_submodule_system, bot_sup_eq,
    ← Sub.h_identity, image_rel, slope_pre]
  simp only [mulId,zero_smul,Sub.comap_submodule_eq_top,top_inf_eq,image_rel]

variable {D : Data} (h : Arithmetic D) (p : Nat.Primes)

theorem not_split : ¬ Retracts (badColumn Unit (p.val : ℤ)) := by
  intro r
  obtain ⟨L,e⟩ := r.cast (AlgebraicClosureZMod p)
  rw [badColumn,cast_product,cast_scalar_identity,
    (CharP.intCast_eq_zero_iff _ p.val (p.val : ℤ)).mpr dvd_rfl,
    mulId,zero_smul,Matrix.mul_zero,Matrix.mul_zero] at e
  exact zero_ne_one (α := Matrix Unit Unit (AlgebraicClosureZMod p)) e

theorem no_quotient_row (q : ℤ) :
    Matrix.fromCols (0 : Matrix I I ℤ) (1 : Matrix I I ℤ) * badColumn I q = 0 := by
  rw [badColumn,slope,← Matrix.mul_assoc,Matrix.fromCols_mul_fromRows]
  simp [mulId]

include h

omit [DecidableEq I] in
theorem top_mass : dim D.q.M (⊤ : D.q.M.Sub I) = Fintype.card I := by
  have r : (dim D.q.M (⊤ : D.q.M.Sub I)).toReal = Fintype.card I := by
    change FiniteMassSubmoduleSystem.rank (M := D.q.M) (⊤ : D.q.M.Sub I) = _
    rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass,h.gaussian.mass,mul_one]
  rw [← ENNReal.ofReal_toReal (dim_finite _ _), r, ENNReal.ofReal_natCast]

theorem bad_length (T : D.q.M.Sub I) (n : ℕ) :
    cost D p n (badPair I (p.val : ℤ)) ((⊥ : D.q.M.Sub I).directSum T) =
      (↑(min n 1) : ℝ≥0∞) * dim D.q.M T := by
  have a := balance h p (badPair I (p.val : ℤ)) ((⊥ : D.q.M.Sub I).directSum T) n
  apply (ENNReal.add_left_inj (cost_finite h p (badPair I (p.val : ℤ))
    ((⊥ : D.q.M.Sub I).directSum T) n).2).mp
  have nz := Int.natCast_ne_zero.mpr p.2.ne_zero
  have : Fact p.val.Prime := ⟨p.2⟩
  rw [a, bad_cast, dim, ← Sub.sub_eq_bot_measured_systems, bad_size,
    scalar_preimage _ _ (Int.cast_ne_zero.mpr nz), (h.places p).direct, sp_zero h,
    sum_floor, bad_size]
  have b := one_balance h p T n (p.val : ℤ)
  rw [padicValInt_self, ite_eq_right (Int.cast_ne_zero.mpr nz), toll, top_sup_eq,
    inf_top_eq] at b
  exact b.symm

theorem failed_prediction (n : ℕ) (pos : 0 < n) :
    cost D p n (badPair Unit (p.val : ℤ))
      ((⊥ : D.q.M.Sub Unit).directSum (⊤ : D.q.M.Sub Unit)) = 1 ∧
    slot D p (⊥ : D.q.M.Sub Unit) ⊤ n 0 = 0 := by
  rw [bad_length h, min_eq_right pos, top_mass h, Fintype.card_unit,
    slot,ite_eq_left rfl,profile,directed,sp_zero h,bot_sup_eq,above h p]
  simp

end SmithLayers.Measure
