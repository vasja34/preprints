module

public import Borrowing.SignCuts
public import Borrowing.Simultaneous

@[expose] public section

/-! The first m moments, including mass, determine an m-entry spectrum with zeros. -/
noncomputable section
namespace Borrowing
open Real Finset Filter Topology
variable {m : ℕ} {a b : Fin m → ℝ}

theorem signed_increment {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hne : u ≠ v)
    {F g : ℝ → ℝ} (hF : ContinuousOn F (Set.Ici 0))
    (hg : ∀ x, 0 < x → HasDerivAt F (g x) x)
    (hp : ∀ x, min u v < x → x < max u v → 0 < (u-v)*g x) :
    F v < F u := by
  rcases hne.lt_or_gt with h|h
  · obtain ⟨x,⟨hx,hy⟩,he⟩ := exists_hasDerivAt_eq_slope F g h
      (hF.mono (fun _ h => hu.trans h.1)) (fun _ h => hg _ (hu.trans_lt h.1))
    have ht := hp x (by rwa [min_eq_left h.le]) (by rwa [max_eq_right h.le])
    rw [he,show u-v=-(v-u) by ring,neg_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')] at ht
    linarith
  obtain ⟨x,⟨hx,hy⟩,he⟩ := exists_hasDerivAt_eq_slope F g h
    (hF.mono (fun _ h => hv.trans h.1)) (fun _ h => hg _ (hv.trans_lt h.1))
  have ht := hp x (by rwa [min_eq_right h.le]) (by rwa [max_eq_left h.le])
  rw [he,mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')] at ht
  exact sub_pos.mp ht

theorem ordered_moment_identity (ha : Antitone a) (hb : Antitone b)
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i) (h : sameAtoms m a b) : a = b := by
  by_contra hn
  let s := univ.filter (fun i => a i ≠ b i)
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hn' : ∀ i ∈ s, a i ≠ b i := fun i h => (mem_filter.mp h).2
  obtain ⟨c,rs,hl,_,hp⟩ := cuts_exist ha hb ha0 hb0 s hs hn'
  have hm : s.card ≤ m := by simpa using card_le_univ s
  obtain ⟨F,hF,hg,he⟩ := cut_primitive h c rs 0 (by omega)
  simp only [pow_zero,one_mul] at hg
  have hi (i) (hi : i ∈ s) : F (b i) < F (a i) :=
    signed_increment (ha0 i) (hb0 i) (hn' i hi) hF hg (hp i hi)
  apply (ne_of_lt (sum_lt_sum (s:=univ) (f:=fun i => F (b i))
    (g:=fun i => F (a i)) ?_ ?_)) he.symm
  · intro i hmem
    by_cases hh : a i = b i
    · exact (congrArg F hh).symm.le
    exact (hi i (mem_filter.mpr ⟨hmem,hh⟩)).le
  obtain ⟨i,him⟩ := hs
  exact ⟨i,mem_univ i,hi i him⟩

theorem short_identity {r p : Spectrum m} (h : agrees m r p) : sorted r = sorted p := by
  apply ordered_moment_identity (Tuple.antitone_sortDesc r) (Tuple.antitone_sortDesc p)
    (fun _ => r.nonneg _) (fun _ => p.nonneg _)
  intro j hj
  exact (sum_sorted r (atomMoment j)).trans ((h j hj).trans (sum_sorted p (atomMoment j)).symm)

theorem short_mismatch {r p : Spectrum m} (hne : sorted r ≠ sorted p) :
    ∃ l : ℕ, 1 ≤ l ∧ l < m ∧ agrees l r p ∧ moment p l ≠ moment r l := by
  obtain ⟨l,hl,_,h,hd⟩ := first_mismatch hne
  refine ⟨l,hl,?_,h,hd⟩
  by_contra! hb
  exact hne (short_identity (fun j hj => h j (hj.trans_le hb)))

theorem short_universal_order (m K : ℕ) [NeZero m] [NeZero K] (hK : m-1 ≤ K)
    (r p : Spectrum m) (hne : sorted r ≠ sorted p) :
    ∃ l : ℕ, 1 ≤ l ∧ l < m ∧ agrees l r p ∧ moment p l ≠ moment r l ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    c ≤ log (n+1 : ℕ)^l * best (n+1) r p ∧
    log (n+1 : ℕ)^l * best (n+1) r p ≤
      log (n+1 : ℕ)^l * cost (profile K (n+1)) r p ∧
    log (n+1 : ℕ)^l * cost (profile K (n+1)) r p ≤ C := by
  obtain ⟨l,hl,hk,h,hd⟩ := short_mismatch hne
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have hlk : l ≤ K := by omega
  let _ : NeZero l := ⟨by omega⟩
  have hc := moment_budget_pos m K
  have ht := zero_lt_one.trans_le (depth_ge m K)
  refine ⟨l,hl,hk,h,hd,_,allOrdersBudget m K,
    div_pos (abs_pos.mpr (sub_ne_zero.mpr hd)) (converse_budget_pos m l),
    by unfold allOrdersBudget; positivity,?_⟩
  filter_upwards [log_rank_limit.eventually (eventually_ge_atTop (width K))] with n hn
  have hu : width l ≤ width K :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlk) (by norm_num)
  refine ⟨(hierarchy m l _ (hu.trans hn) r p h).1,?_,simultaneous m _ _ hn r p l hlk h⟩
  exact mul_le_mul_of_nonneg_left (best_le _ _ _) (pow_nonneg (log_natCast_nonneg _) _)

end Borrowing
