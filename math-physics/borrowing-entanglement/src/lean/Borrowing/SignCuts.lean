module

public import Borrowing.Primitives

@[expose] public section

/-! One real root for each switch of direction between ordered intervals. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {n : ℕ} {a b : Fin n → ℝ} {s : Finset (Fin n)}

theorem same_direction {d e z : ℝ} (h : 0 < d*e) (h' : 0 < e*z) : 0 < d*z := by
  rcases mul_pos_iff.mp h with ⟨hd,he⟩|⟨hd,he⟩ <;>
    rcases mul_pos_iff.mp h' with ⟨hu,hz⟩|⟨hu,hz⟩
  · exact mul_pos hd hz
  · exact False.elim ((not_lt_of_ge he.le) hu)
  · exact False.elim ((not_lt_of_ge hu.le) he)
  exact mul_pos_of_neg_of_neg hd hz

theorem opposite_gap {u v w y : ℝ} (ha : w ≤ u) (hb : y ≤ v)
    (ho : (u-v)*(w-y) < 0) : max w y ≤ min u v := by
  rcases mul_neg_iff.mp ho with ⟨h,g⟩|⟨h,g⟩ <;>
    apply max_le <;> apply le_min <;> linarith

def intervalSigns (a b : Fin n → ℝ) (s : Finset (Fin n)) (c : ℝ) (rs : List ℝ) :=
  ∀ i ∈ s, ∀ x, min (a i) (b i) < x → x < max (a i) (b i) →
    0 < (a i - b i)*cutProduct c rs (-log x)

def firstSign (a b : Fin n → ℝ) (i : Fin n) (c : ℝ) (rs : List ℝ) :=
  ∀ x, min (a i) (b i) < x → 0 < (a i-b i)*cutProduct c rs (-log x)

theorem signs_prepend {i : Fin n} {c : ℝ} {rs : List ℝ}
    (h : intervalSigns a b (s.erase i) c rs) (hi : firstSign a b i c rs) :
    intervalSigns a b s c rs := by
  intro l hl x hx hu
  by_cases hli : l = i
  · subst l; exact hi x hx
  exact h l (mem_erase.mpr ⟨hli,hl⟩) x hx hu

theorem cuts_exist (ha : Antitone a) (hb : Antitone b)
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (s : Finset (Fin n)) (hs : s.Nonempty) (hne : ∀ i ∈ s, a i ≠ b i) :
    ∃ c : ℝ, ∃ rs : List ℝ, rs.length < s.card ∧
      firstSign a b (s.min' hs) c rs ∧ intervalSigns a b s c rs := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let i := s.min' hs
    have hi : i ∈ s := min'_mem _ _
    have hi0 := sub_ne_zero.mpr (hne i hi)
    have hc := card_erase_add_one hi
    by_cases ht : (s.erase i).Nonempty
    · let j := (s.erase i).min' ht
      have hj := (mem_erase.mp (show j ∈ s.erase i from min'_mem _ _)).2
      have hj0 := sub_ne_zero.mpr (hne j hj)
      have hij : i ≤ j := min'_le s j hj
      obtain ⟨c,rs,hl,hf,hg⟩ := ih _ (erase_ssubset hi) ht
        (fun l h => hne l (mem_erase.mp h).2)
      rcases (mul_ne_zero hi0 hj0).lt_or_gt with ho|ho
      · let d := min (a i) (b i)
        have hv : max (a j) (b j) ≤ d := opposite_gap (ha hij) (hb hij) ho
        have hd : 0 < d := lt_of_lt_of_le (by
          rcases (hne j hj).lt_or_gt with h|h
          · exact (lt_of_le_of_lt (ha0 j) h).trans_le (le_max_right _ _)
          exact (lt_of_le_of_lt (hb0 j) h).trans_le (le_max_left _ _)) hv
        have he : firstSign a b i c (log d :: rs) := by
          intro x hx
          have hp := hf x (min_le_max.trans hv |>.trans_lt hx)
          have hd' : -log x+log d < 0 := by linarith only [log_lt_log hd hx]
          rw [cutProduct,← mul_assoc]
          exact same_direction (e:=a j-b j)
            (by rw [mul_right_comm]; exact mul_pos_of_neg_of_neg ho hd') hp
        refine ⟨c,log d :: rs,by simp only [List.length_cons]; omega,he,
          signs_prepend (i:=i) ?_ he⟩
        intro l hmem x hx hu
        have hjl : j ≤ l := min'_le (s.erase i) l hmem
        have hx0 : 0 < x := (le_min (ha0 l) (hb0 l)).trans_lt hx
        have hxd : x < d := hu.trans_le ((max_le_max (ha hjl) (hb hjl)).trans hv)
        rw [cutProduct,mul_left_comm]
        exact mul_pos (by linarith only [log_lt_log hx0 hxd]) (hg l hmem x hx hu)
      have he : firstSign a b i c rs := fun x hx =>
        same_direction ho (hf x ((min_le_min (ha hij) (hb hij)).trans_lt hx))
      exact ⟨c,rs,by omega,he,signs_prepend hg he⟩
    have he : firstSign a b i (a i-b i) [] := fun _ _ => mul_self_pos.mpr hi0
    refine ⟨_,[],by simp only [List.length_nil]; omega,he,signs_prepend (i:=i) ?_ he⟩
    exact fun l hl => False.elim (ht ⟨l,hl⟩)

end Borrowing
