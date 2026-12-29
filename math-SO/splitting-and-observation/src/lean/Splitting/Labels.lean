import Splitting.Samples

namespace Splitting
open Term

def stripe (x : Term) := decide (weight x % 4 < 2)
def flippedStripe (x : Term) := stripe (mirror x)

theorem stripe_object : Respects stripe ∧ Respects flippedStripe := by
  have h : Respects stripe := by
    intro x y xy
    simp only [stripe,(weight_iff _ _).mp xy]
  exact ⟨h, fun _ _ e => h _ _ (mirror_congr e)⟩

theorem relabel_fails :
    Tells (PairOf c a) ∧ (∀ x, row stripe a c x = row flippedStripe b c x) ∧
    (∀ x, row stripe a a x = (!row flippedStripe b a x)) ∧ ¬Blind stripe ∧ ¬Blind flippedStripe := by
  refine ⟨neighbours,?_,?_,fun h => Bool.noConfusion (h a a a),
    fun h => Bool.noConfusion (h a a a)⟩
  · intro x
    rw [row_a,row_b,flippedStripe,mirror,reverse_twice,mirror]
  · intro x
    rw [row_a,row_b,flippedStripe,mirror,reverse_twice,mirror]
    change decide ((weight x + 1) % 4 < 2) = (!decide ((weight x + -1) % 4 < 2))
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
    omega

end Splitting
