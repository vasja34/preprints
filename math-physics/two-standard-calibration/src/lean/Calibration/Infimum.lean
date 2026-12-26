module
public import Calibration.Rate
@[expose] public section
noncomputable section
namespace Calibration
open Real

theorem anchor {a e : ℝ} {N : ℕ} (ha : 1 < a) (hn : 0 < N) (he : 0 ≤ e) :
    cert a N e (1+e) := by
  refine ⟨fun _ => [(0,1)], ⟨fun _ _ _ _ => rfl,fun _ => ⟨hn,?_⟩⟩,?_⟩
  · simp [legal,show 0 ≤ a by linarith]
  intro C m h t ht
  have hi := h (0,1) (by simp)
  simp [defect] at hi
  rw [defect,abs_le]
  constructor <;> linarith [ht.1,ht.2,m ht.1,m ht.2,(abs_le.mp hi).2]

def optimalRate (a : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 0 < N → ∀ e : ℝ, 0 ≤ e → e ≤ 1/2 →
    value a N e ≤ K * (1/(N:ℝ) + √e)

theorem order_criterion {a : ℝ} (ha : 1 < a) : optimalRate a ↔ bad a := by
  rw [← classification ha]
  constructor
  · rintro ⟨K,hK,h⟩
    refine ⟨2*K,by positivity,fun N hn e he ht => ?_⟩
    have hs : {b : ℝ | cert a N e b}.Nonempty := ⟨_,anchor ha hn he⟩
    have hr : value a N e < 2*K * (1/(N:ℝ)+√e) := by
      have hd : 0 < K * (1/(N:ℝ)+√e) := by positivity
      linarith [h N hn e he ht]
    obtain ⟨b,hb,hl⟩ := exists_lt_of_csInf_lt hs hr
    exact weaken hb hl.le
  · rintro ⟨K,hK,h⟩
    exact ⟨K,hK,fun N hn e he ht =>
      csInf_le ⟨_,fun _ hb => budget_lower ha he hb⟩ (h N hn e he ht)⟩

theorem rate_lower {a e : ℝ} {N : ℕ} (ha : 1 < a) (hn : 0 < N) (he : 0 ≤ e) (ht : e ≤ 1/2) :
    1/(N:ℝ)+√e ≤ (1+4*π)*value a N e := by
  have hp := pi_pos
  have hs : {b : ℝ | cert a N e b}.Nonempty := ⟨_,anchor ha hn he⟩
  have h1 : 1/(N:ℝ) ≤ value a N e := le_csInf hs fun _ hb => budget_lower ha he hb
  have h2 : √e/(4*π) ≤ value a N e := le_csInf hs fun _ hb => precision_lower ha he ht hb
  linarith [(div_le_iff₀ (by positivity)).mp h2]

end Calibration
