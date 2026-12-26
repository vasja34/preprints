module

public import SmithLayers.Reduction

@[expose] public section

noncomputable section
namespace SmithLayers.Measure
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open scoped ENNReal

variable {D : Data} (h : Arithmetic D) (p : Nat.Primes) {A B C E I : Type}
  [Fintype A] [Fintype B] [Fintype C] [Fintype E] [Fintype I]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq I]
  {J : Matrix E A ℤ} {K : Matrix E B ℤ} {π : Matrix C E ℤ} {q : B → ℤ}

def spectrum (p : Nat.Primes) (q : B → ℤ) (n : ℕ) : ℕ :=
  ∑ b, if q b = 0 then n else min n (padicValInt p.val (q b))

omit [DecidableEq B] in
theorem spectrum_zero (q : B → ℤ) (n : ℕ) :
    spectrum p q n = zeros q * n + ∑ b, min n (padicValInt p.val (q b)) := by
  rw [spectrum, zeros, ← smul_eq_mul, ← Finset.sum_const, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases e : q b = 0 <;> simp [e, padicValInt.zero]

omit [DecidableEq B] in
theorem spectrum_mono (q : B → ℤ) : Monotone (spectrum p q) := by
  intro r s le
  exact Finset.sum_le_sum fun b _ => by
    by_cases e : q b = 0
    · simpa only [e, ↓reduceIte] using le
    simp only [e, ↓reduceIte]
    exact min_le_min_right _ le

omit [DecidableEq B] in
theorem first_drop (q : B → ℤ) : spectrum p q 1 = drops p q := by
  have : Fact p.val.Prime := ⟨p.property⟩
  rw [drops, ← Nat.cast_id (Finset.card _), ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro b _
  have e := padicValInt_dvd_iff (p := p.val) 1 (q b)
  rw [pow_one] at e
  by_cases a : q b = 0
  · simp [a]
  by_cases b' : 1 ≤ padicValInt p.val (q b)
  · simp [a, e, b']
  · have m : padicValInt p.val (q b) = 0 := by omega
    simp [a,e,m]

include h

omit h [DecidableEq I] in
theorem same_input (S : D.q.M.Sub I) (n : ℕ) :
    profile D p S S n = n * dim D.q.M S := by
  rw [profile, directed, (D.T p).rel_eq_zero_of_le le_sup_left, tsub_zero]

theorem equal_marks (S : D.q.M.Sub I) (n : ℕ)
    (j : QuotientRows J π) (k : Retracts K) (g : Presents (π * K) q) :
    cost D p n (pairMap I J K) (pairInput A B S S) =
      (↑(∑ b, min n (padicValInt p.val (q b))) : ℝ≥0∞) * dim D.q.M S := by
  rw [split_sum h p S S n j k g, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [slot]
  split
  · rename_i e
    rw [e, same_input, inf_idem, tsub_self, padicValInt.zero]
    simp
  · exact same_input p S _

theorem graph_slot (U : D.q.M.Sub I) (a : ℤ) (nz : a ≠ 0) (n : ℕ) (b : ℤ) :
    slot D p (graph D U 0) (graph D U a) n b =
      (↑(if b = 0 then min n (padicValInt p.val a) else
        min (min n (padicValInt p.val a)) (padicValInt p.val b)) : ℝ≥0∞) * dim D.q.M U := by
  rw [slot]
  split
  · rw [graph_disjoint U nz, dim, (D.q.M.rel_eq_zero_of_le le_rfl), mul_zero, tsub_zero]
    exact graph_profile h p U a nz n
  · rw [graph_profile h p U a nz, min_right_comm]

theorem graph_pair (U : D.q.M.Sub I) (a : ℤ) (nz : a ≠ 0) (n : ℕ)
    (j : QuotientRows J π) (k : Retracts K) (g : Presents (π * K) q) :
    cost D p n (pairMap (I ⊕ I) J K) (pairInput A B (graph D U 0) (graph D U a)) =
      spectrum p q (min n (padicValInt p.val a)) * dim D.q.M U := by
  rw [split_sum h p _ _ n j k g, spectrum, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => graph_slot h p U a nz n _

theorem graph_full (U : D.q.M.Sub I) (a : ℤ) (nz : a ≠ 0)
    (j : QuotientRows J π) (k : Retracts K) (g : Presents (π * K) q) :
    full D p (pairMap (I ⊕ I) J K) (pairInput A B (graph D U 0) (graph D U a)) =
      spectrum p q (padicValInt p.val a) * dim D.q.M U := by
  rw [full_limit h]
  refine le_antisymm (iSup_le fun n => ?_) (le_iSup_of_le (padicValInt p.val a) ?_)
  · rw [graph_pair h p U a nz n j k g]
    exact mul_le_mul_left (Nat.cast_le.mpr (spectrum_mono p q (min_le_right _ _))) _
  rw [graph_pair h p U a nz _ j k g, min_self]

theorem graph_gap (U : D.q.M.Sub I) (a : ℤ) (nz : a ≠ 0) (d : (p.val : ℤ) ∣ a)
    (j : QuotientRows J π) (k : Retracts K) (g : Presents (π * K) q) :
    gap D p (pairMap (I ⊕ I) J K) (pairInput A B (graph D U 0) (graph D U a)) =
      drops p q * dim D.q.M U := by
  have e := two_marks_gap h p (graph D U 0) (graph D U a) j k g
  rw [graph_disjoint U nz, graph_reduced h p U _ d, inf_idem, reduction_dim h,
    graph_dim, dim, (D.q.M.rel_eq_zero_of_le le_rfl), mul_zero, add_zero] at e
  exact e

end SmithLayers.Measure
