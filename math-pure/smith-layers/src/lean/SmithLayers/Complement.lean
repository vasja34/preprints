module

public import SmithLayers.Block

@[expose] public section

noncomputable section
namespace SmithLayers.Measure
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open scoped ENNReal

variable {D : Data} (h : Arithmetic D) (p : Nat.Primes)
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] in
theorem directed_join (L : MeasuredSubmoduleSystem.{0} ℤ) (X Y H : L.Sub I) :
    L.rel (X ⊔ H) (Y ⊔ H) = L.rel X (Y ⊔ H) := by
  rw [← L.rel_identity (X ⊔ H) (Y ⊔ H), sup_assoc, sup_eq_right.mpr le_sup_right,
    L.rel_identity]

include h

omit [DecidableEq I] in
theorem cost_mono (B : Matrix J I ℤ) (S : D.q.M.Sub I) :
    Monotone (fun n => cost D p n B S) := by
  intro n m en
  change cost D p n B S ≤ cost D p m B S
  rw [cost, cost, directed_join, directed_join]
  exact (D.T p).rel_bound _ (sup_le_sup_left (deeper h p en) _)

theorem block_full (S T : D.q.M.Sub I) (q : ℤ) (nq : q ≠ 0) :
    full D p (mixed I q) (S.directSum T) = profile D p S T (padicValInt p.val q) := by
  let v := padicValInt p.val q
  have tail (n : ℕ) (e : v ≤ n) :
      cost D p n (mixed I q) (S.directSum T) = profile D p S T v := by
    rw [mixed_at h, slot, ite_eq_right nq, min_eq_right e]
  rw [full_limit h]
  refine le_antisymm (iSup_le fun n => ?_) (le_iSup_of_le v (tail v le_rfl).ge)
  exact (cost_mono h p (mixed I q) (S.directSum T) (le_max_left n v)).trans_eq
    (tail (max n v) (le_max_right _ _))

theorem profile_on_pure (S T : D.q.M.Sub I) (n : ℕ) :
    profile D p S T n =
      (D.T p).rel (D.sp p T ⊓ (D.sp p S ⊔ floorAt D p I n))
        ((D.sp p T).map (mulId I ((p.val : ℤ) ^ n))) := by
  rw [profile_as_interval h, step_scale h p ((h.places p).pure T).1,
    ← ((h.places p).pure T).2.2 _ (Nat.cast_nonneg _)]
  let X := D.sp p T ⊓ (D.sp p S ⊔ floorAt D p I n)
  have a : X ≤ D.sp p T := inf_le_left
  rw [← (D.T p).rel_inf X (D.sp p T ⊓ _), ← inf_assoc, inf_eq_left.mpr a, (D.T p).rel_inf]
  rfl

/-- Theorem 7.2, including depth zero. -/
theorem mixed_complement (S T : D.q.M.Sub I) (e : ℕ) :
    let B := mixed I ((p.val : ℤ) ^ e)
    let P := D.sp p S
    let Q := D.sp p T
    full D p B (S.directSum T) =
      (D.T p).rel (Q ⊓ (P ⊔ floorAt D p I e)) (Q.map (mulId I ((p.val : ℤ) ^ e))) ∧
    full D p B (S.directSum T) + directed D p e Q P = e * dim D.q.M T ∧
    (0 < e → gap D p B (S.directSum T) =
      dim (D.special p).M (D.red p S ⊓ D.red p T)) := by
  dsimp only
  rw [block_full h p S T _ (prime_nonzero _ _), prime_order]
  exact ⟨profile_on_pure h p S T e, profile_balance h p S T e,
    fun he => mixed_residue h p S T _ (prime_nonzero _ _) (dvd_pow_self _ he.ne')⟩

end SmithLayers.Measure
