module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace GaussianGroups

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]

def missed (U C : L) := val U - val (U ⊓ C)

theorem missed_nonnegative (U C : L) : 0 ≤ missed U C :=
  sub_nonneg.mpr (strict.monotone inf_le_left)

theorem missed_subspace {U V : L} (uv : U ≤ V) (C : L) :
    missed U C ≤ missed V C := by
  unfold missed
  linarith [val_sup_add_val_inf U C,val_sup_add_val_inf V C,
    strict.monotone (sup_le_sup uv (le_refl C))]

variable {ι : Type*}

/-- The reference need not be part of the list of observations. -/
theorem impose_all (s : Finset ι) (H : L) (C : ι → L) :
    val H - val (H ⊓ (⨅ i ∈ s, C i)) ≤ ∑ i ∈ s, missed H (C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have h := missed_subspace (inf_le_left : H ⊓ (⨅ i ∈ s, C i) ≤ H) (C j)
    unfold missed at h
    rw [Finset.sum_insert hj, Finset.iInf_insert,inf_comm (C j),←inf_assoc]
    unfold missed at *
    linarith

theorem reference_rank (s : Finset ι) (H Z : L) (C : ι → L)
    (b : ι → ℝ) (hn : ∀ i ∈ s, missed H (C i) ≤ b i)
    {extra : ℝ} (hz : missed H Z ≤ extra) :
    val H - (∑ i ∈ s, b i) - extra ≤ val (Z ⊓ (⨅ i ∈ s,C i)) := by
  let R := ⨅ i ∈ s,C i
  have a : val H - val (H ⊓ R) ≤ ∑ i ∈ s, b i :=
    (impose_all s H C).trans (Finset.sum_le_sum hn)
  have z := (missed_subspace (inf_le_left : H ⊓ R ≤ H) Z).trans hz
  unfold missed at z
  have h := strict.monotone (show (H ⊓ R) ⊓ Z ≤ Z ⊓ R from
    le_inf inf_le_right (inf_le_left.trans inf_le_right))
  change _ ≤ val (Z ⊓ R)
  linarith

/-- Replace all cuts, using only the matched pair losses. -/
theorem replace_cuts (s : Finset ι) (X Y : ι → L) (e : ι → ℝ)
    (loss : ∀ i ∈ s, missed (X i) (Y i) ≤ e i) :
    val (⨅ i ∈ s,X i) ≤ val (⨅ i ∈ s,Y i) + ∑ i ∈ s,e i := by
  let U := ⨅ i ∈ s,X i
  let V := ⨅ i ∈ s,Y i
  have a : ∀ i ∈ s, missed U (Y i) ≤ e i := by
    intro i hi
    exact (missed_subspace (iInf₂_le i hi) (Y i)).trans (loss i hi)
  have t := (impose_all s U Y).trans (Finset.sum_le_sum a)
  change val U ≤ val V + _
  change val U - val (U ⊓ V) ≤ _ at t
  linarith [strict.monotone (inf_le_right : U ⊓ V ≤ V)]

theorem shifted_comparison (s : Finset ι) (X tight Y loose : ι → L) (e : ι → ℝ)
    (r : ∀ i ∈ s, missed (X i) (loose i) ≤ e i)
    (l : ∀ i ∈ s, missed (tight i) (X i) ≤ e i)
    {bar : ℝ} (up : val (⨅ i ∈ s,loose i) ≤ val (⨅ i ∈ s,Y i) + bar)
    (dn : val (⨅ i ∈ s,Y i) ≤ val (⨅ i ∈ s,tight i) + bar) :
    |val (⨅ i ∈ s,X i) - val (⨅ i ∈ s,Y i)| ≤ bar + ∑ i ∈ s,e i := by
  exact abs_le.mpr ⟨by linarith [replace_cuts s _ _ _ l], by linarith [replace_cuts s _ _ _ r]⟩

theorem raise_to_blocks {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q) (n : ℕ) :
    q^n - p^n ≤ n*(q-p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := mul_le_mul_of_nonneg_right (pow_le_one₀ hp (hpq.trans hq) (n:=n))
      (sub_nonneg.mpr hpq)
    have b := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr
      (pow_le_pow_left₀ hp hpq n))
    rw [pow_succ,pow_succ,Nat.cast_succ]
    nlinarith

end GaussianGroups
