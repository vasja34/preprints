module
public import Calibration.Examples
public import Calibration.Ledger
@[expose] public section
noncomputable section
namespace Calibration
open Real

theorem hand_nodes :
    node (√2) 1 = √2-1 ∧ node (√2) 2 = 2*√2-2 ∧ node (√2) 3 = 3*√2-4 ∧
    node (√2) 4 = 4*√2-5 := by
  obtain ⟨a,b,c,d⟩ := hand_steps
  have h0 := node_next ratio.1 0
  have h1 := node_next ratio.1 1
  have h2 := node_next ratio.1 2
  have h3 := node_next ratio.1 3
  have z : node (√2) 0 = 0 := by simp [node]
  norm_num [a,b,c,d,z] at h0 h1 h2 h3
  repeat' apply And.intro
  all_goals linarith

theorem hand_sharp {e : ℝ} (he : 0 ≤ e) :
    cert (√2) 10 e (3*√2-4+9*e) := by
  refine ⟨fun _ => walk (√2) 4, ⟨fun _ _ _ _ => rfl,fun _ => ⟨ten_queries.le,walk_legal ratio.1 4⟩⟩,?_⟩
  intro C m h t ht
  obtain ⟨h1,h2,h3,h4⟩ := hand_nodes
  obtain ⟨h5,h6,h7,h8,h9⟩ := hand_order
  have hf : 7/5 < √2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hw : ∀ i ≤ 4, |defect C (node (√2) i)| ≤ 9*e := by
    intro i hi
    have hi' : (i:ℝ) ≤ 4 := by exact_mod_cast hi
    have ha : (i:ℝ)*√2 < 6 := by nlinarith [sqrt_nonneg 2]
    have hd : ⌊(i:ℝ)*√2⌋ < 6 := by
      exact_mod_cast lt_of_le_of_lt (Int.floor_le _) ha
    have hd' : (⌊(i:ℝ)*√2⌋:ℝ) ≤ 5 := by exact_mod_cast (by omega : ⌊(i:ℝ)*√2⌋ ≤ 5)
    exact (prefix_error ratio.1 4 h i hi).trans (mul_le_mul_of_nonneg_right (by linarith) he)
  have a := hw 1 (by decide)
  have b := hw 2 (by decide)
  have c := hw 3 (by decide)
  have d := hw 4 (by decide)
  rw [h1] at a
  rw [h2] at b
  rw [h3] at c
  rw [h4] at d
  have z : |defect C 0| ≤ 9*e := by simpa [defect] using he
  have u : |defect C 1| ≤ 9*e := (walk_error ratio.1 (by simp : √2 ≤ ((2:ℕ):ℝ))
    he 4 h).1.trans (by linarith)
  rcases le_total t (3*√2-4) with ht'|h10
  · exact local_bound m ht.1 ht' z c (by linarith)
  rcases le_total t (√2-1) with ht'|h11
  · exact local_bound m h10 ht' c a (by linarith)
  rcases le_total t (4*√2-5) with ht'|h12
  · exact local_bound m h11 ht' a d (by linarith)
  rcases le_total t (2*√2-2) with ht'|h13
  · exact local_bound m h12 ht' d b (by linarith)
  exact local_bound m h13 ht.2 b u (by linarith)

end Calibration
