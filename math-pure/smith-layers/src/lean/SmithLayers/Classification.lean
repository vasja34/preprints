module

public import SmithLayers.IntegralCut
public import SmithLayers.Rational

@[expose] public section

noncomputable section
namespace SmithLayers.Weighted
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Integral Finset
open scoped ENNReal

open Pascal ArithmeticProofFramework

variable {n : ℕ}

theorem content_prime {p k : ℕ} (hp : p.Prime) (hk : 0 < k) : content (p^k) = p := by
  have a : IsPrimePow (p^k) := (isPrimePow_nat_iff _).mpr ⟨p,k,hp,hk,rfl⟩
  rw [Pascal.value (one_lt_pow₀ hp.one_lt hk.ne'),ite_eq_left a,hp.pow_minFac hk.ne']

theorem prime_test (b : 1 < n) {p : ℕ} (hp : p.Prime) :
    p ∣ content n ↔ ∃ k, 0 < k ∧ p^k = n := by
  constructor
  · rw [Pascal.value b]
    split
    · rename_i a
      obtain ⟨r,k,u,v,e⟩ := (isPrimePow_nat_iff _).mp a
      subst n
      rw [u.pow_minFac v.ne',Nat.dvd_prime u]
      rintro (w|w)
      · exact (hp.ne_one w).elim
      · exact ⟨k,v,by rw [w]⟩
    exact fun h => (hp.not_dvd_one h).elim
  rintro ⟨k,a,rfl⟩
  rw [content_prime hp a]

open Classical in
theorem parity_test (b : 1 < n) :
    eps n = if ∃ k, 0 < k ∧ 2^k = n then 2 else 1 := by
  simp only [← prime_test b Nat.prime_two,eps]
  split
  · exact Nat.gcd_eq_right_iff_dvd.mpr ‹_›
  exact ((Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_right _ _)).resolve_right
    (mt Nat.gcd_eq_right_iff_dvd.mp ‹_›)

theorem content_pos (b : 1 < n) : 0 < content n := by
  rw [Pascal.value b]
  split
  · exact Nat.minFac_pos _
  · decide

theorem eps_pos (b : 1 < n) : 0 < eps n := by
  rw [parity_test b]
  split <;> decide

theorem base_ordered (n : ℕ) : OrderedFactors (baseEntries n) := by
  unfold baseEntries OrderedFactors
  split
  · decide
  split
  · decide
  constructor
  · intro i
    fin_cases i <;> simp; positivity
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- Weight and depth in integral bases of the original word matrix. -/
theorem cut_smith (a : 1 ≤ n) : Smith (cut n plain) (entries n) :=
  ⟨(cut_diagonal a).rectangular, pad_ordered _ _ (base_ordered n)⟩

theorem field_count (a : 1 ≤ n) (K : Type) [Field K] [DecidableEq K] :
    (intMatrixCast K (cut n plain)).rank =
      Fintype.card (Pivots n) + ∑ i, if (baseEntries n i : K) = 0 then 0 else 1 := by
  rw [field_sum (cut_diagonal a)]
  simp [entries,padded,Fintype.sum_sum_type]
  rfl

theorem cut_rank (a : 1 ≤ n) :
    (intMatrixCast ℚ (cut n plain)).rank =
      Fintype.card (Pivots n) + if n = 1 then 1 else if n = 2 then 2 else 3 := by
  rw [field_count a]
  by_cases i : n = 1
  · subst n
    norm_num [baseEntries,Fin.sum_univ_three]
  by_cases j : n = 2
  · subst n
    norm_num [baseEntries,Fin.sum_univ_three]
  have g := (content_pos (show 1 < n + 1 by omega)).ne'
  have e := (eps_pos (show 1 < n by omega)).ne'
  simp [baseEntries,i,j,Fin.sum_univ_three,g,e]

theorem cut_index (a : 1 ≤ n) :
    (columns (cut n plain)).relIndex (saturation (columns (cut n plain))) =
      if n = 1 then 2 else if n = 2 then 9 else content (n+1)^3 * eps n := by
  rw [(cut_smith a).1.index, entries, pad_volume, volume_all,Fin.prod_univ_three]
  by_cases i : n = 1
  · subst n
    decide
  by_cases j : n = 2
  · subst n
    decide
  have g := (content_pos (show 1 < n + 1 by omega)).ne'
  have e := (eps_pos (show 1 < n by omega)).ne'
  simp [baseEntries,i,j,g,e,Int.natAbs_mul]
  ring

theorem augmented_rank (n : ℕ) {Z : Type} [Fintype Z] [DecidableEq Z]
    (f : ℕ → Z → ℤ) (K : Type) [Field K] :
    (intMatrixCast K (cut n f)).rank =
      Fintype.card (Pivots n) + (intMatrixCast K (panel n f).transpose).rank := by
  classical
  obtain ⟨q,u⟩ := smith_exists (panel n f)
  rw [field_sum (cut_reduce u.1.reform), rank_transpose, field_sum u.1.reform]
  simp [padded,Fintype.sum_sum_type]
  rfl

theorem augmented_smith (n : ℕ) {Z : Type} [Fintype Z] [DecidableEq Z]
    (f : ℕ → Z → ℤ) {W : Type} [Fintype W] [DecidableEq W] {q : W → ℤ}
    (e : Smith (panel n f) q) :
    Smith (cut n f) (padded (Pivots n) (FreeTags n) q) :=
  ⟨(cut_reduce e.1.reform).rectangular, pad_ordered _ _ e.2⟩

end SmithLayers.Weighted
