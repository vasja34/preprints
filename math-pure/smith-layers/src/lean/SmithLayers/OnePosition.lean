module

public import SmithLayers.Saturation

@[expose] public section

noncomputable section
namespace SmithLayers.Measure
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open scoped ENNReal

variable {I : Type} [Fintype I]

/-- The two independent tests on the second input, in inverse-image order. -/
def toll {R : Type} [CommRing R] [DecidableEq I] (M : MeasuredSubmoduleSystem.{0} R)
    (P Q H : M.Sub I) (q : R) : ℝ≥0∞ :=
  M.rel Q (H.comap (mulId I q) ⊓ (P ⊔ H))

theorem toll_zero {R : Type} [CommRing R] [DecidableEq I] (M : MeasuredSubmoduleSystem.{0} R)
    (P Q H : M.Sub I) : toll M P Q H 0 = M.rel Q (P ⊔ H) := by
  simp [toll, mulId]

theorem toll_field {K : Type} [Field K] [DecidableEq I] (M : FiniteMassSubmoduleSystem.{0} K)
    (P Q : M.Sub I) (q : K) (nq : q ≠ 0) :
    toll M.toMeasuredSubmoduleSystem P Q ⊥ q = dim M Q := by
  rw [toll, scalar_preimage _ q nq, bot_inf_eq]
  rfl

theorem toll_field_zero {K : Type} [Field K] [DecidableEq I] (M : FiniteMassSubmoduleSystem.{0} K)
    (P Q : M.Sub I) :
    toll M.toMeasuredSubmoduleSystem P Q ⊥ 0 + dim M (Q ⊓ P) = dim M Q := by
  rw [toll_zero, sup_bot_eq, ← M.rel_inf, dim, ← M.rel_add bot_le inf_le_left]
  rfl

variable {D : Data} (h : Arithmetic D) (p : Nat.Primes)

def profile (D : Data) (p : Nat.Primes) (S T : D.q.M.Sub I) (n : ℕ) : ℝ≥0∞ :=
  n * dim D.q.M T - directed D p n (D.sp p T) (D.sp p S)

def slot (D : Data) (p : Nat.Primes) (S T : D.q.M.Sub I) (n : ℕ) (q : ℤ) : ℝ≥0∞ :=
  if q = 0 then profile D p S T n - n * dim D.q.M (S ⊓ T)
  else profile D p S T (min n (padicValInt p.val q))

theorem dim_times (S : D.q.M.Sub I) (n : ℕ) : (n : ℝ≥0∞) * dim D.q.M S ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (dim_finite _ _)

include h

theorem profile_balance (S T : D.q.M.Sub I) (n : ℕ) :
    profile D p S T n + directed D p n (D.sp p T) (D.sp p S) = n * dim D.q.M T := by
  apply tsub_add_cancel_of_le
  rw [← above h p T n]
  exact (D.T p).rel_bound _ le_sup_right

theorem finite_profile (S T : D.q.M.Sub I) (n : ℕ) :
    profile D p S T n ≠ ∞ ∧ directed D p n (D.sp p T) (D.sp p S) ≠ ∞ := by
  rw [← ENNReal.add_ne_top, profile_balance h]
  exact dim_times _ _

theorem profile_as_interval (S T : D.q.M.Sub I) (n : ℕ) :
    profile D p S T n =
      (D.T p).rel (D.sp p T ⊓ (D.sp p S ⊔ floorAt D p I n)) (floorAt D p I n) := by
  symm
  apply ENNReal.eq_sub_of_add_eq (finite_profile h p S T n).2
  rw [add_comm, directed, ← meet_rel, inf_eq_right.mpr le_sup_right, above h p]

theorem intersection_bound (S T : D.q.M.Sub I) (n : ℕ) :
    (n : ℝ≥0∞) * dim D.q.M (S ⊓ T) ≤ profile D p S T n := by
  rw [← above h p _ n, profile_as_interval h, show D.sp p (S ⊓ T) = D.sp p S ⊓ D.sp p T from
    (specialization h p).comap_matrix_eq _ _]
  exact (D.T p).rel_bound_enn_real (le_inf inf_le_right (inf_le_left.trans le_sup_left)) _

theorem local_toll [DecidableEq I] (S T : D.q.M.Sub I) (q : ℤ) (nq : q ≠ 0) (n : ℕ) :
    toll (D.T p).toMeasuredSubmoduleSystem (D.sp p S) (D.sp p T) (floorAt D p I n) q =
      ↑(n - padicValInt p.val q) * dim D.q.M T +
        directed D p (min n (padicValInt p.val q)) (D.sp p T) (D.sp p S) := by
  let r := n - padicValInt p.val q
  let m := min n (padicValInt p.val q)
  have em : r + m = n := Nat.sub_add_min_cancel _ _
  have a := (h.places p).pure T
  have ar : (D.T p).rel (D.sp p T) ((D.T p).scale r (D.sp p T)) = r * dim D.q.M T := by
    rw [← a.2.2 _ (Nat.cast_nonneg r), (D.T p).rel_inf]
    exact above h p _ r
  rw [toll, meet_rel, ← (D.T p).rel_inf (D.sp p T) ((floorAt D p I n).comap _),
    scalar_cut h p T q nq n, ar, ← step_scale h p a.1 r, image_rel]
  have e := pull_thickening h p S T r m
  rw [em] at e
  rw [← (D.T p).rel_inf (D.sp p T), e, (D.T p).rel_inf]
  rfl

/-- Single-position conservation without converting an infinite value to zero. -/
theorem slot_balance [DecidableEq I] (S T : D.q.M.Sub I) (n : ℕ) (q : ℤ) :
    slot D p S T n q +
      toll (D.T p).toMeasuredSubmoduleSystem (D.sp p S) (D.sp p T) (floorAt D p I n) q =
    n * toll D.q.M.toMeasuredSubmoduleSystem S T ⊥ (q : ℚ) := by
  by_cases e : q = 0
  · subst q
    rw [slot, ite_eq_left rfl, Int.cast_zero, toll_zero]
    apply (ENNReal.add_left_inj (dim_times (S ⊓ T) n)).mp
    rw [add_right_comm, tsub_add_cancel_of_le (intersection_bound h p S T n),
      ← mul_add, inf_comm S T, toll_field_zero]
    exact profile_balance h p S T n
  rw [slot, ite_eq_right e, toll_field _ _ _ _ (Int.cast_ne_zero.mpr e), local_toll h p S T q e,
    add_left_comm, profile_balance h, ← add_mul, ← Nat.cast_add, Nat.sub_add_min_cancel]

end SmithLayers.Measure
