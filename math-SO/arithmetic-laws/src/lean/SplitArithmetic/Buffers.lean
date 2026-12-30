import SplitArithmetic.Sheets

/-! The correction has identical columns and acts trivially on classes.
A nonempty output is required even for the zero action on classes. -/
namespace SplitArithmetic
open Matrix

variable {ι : Type} {P M : ArrayZ ι} {x : Col ι}
variable [Fintype ι]

def pad (h : Col ι) : ArrayZ ι := Matrix.of fun i _ => h i

theorem pad_action (h x : Col ι) : pad h *ᵥ x = size x • h := by
  funext i
  change (∑ j, h i * x j) = (∑ j, x j) * h i
  rw [← Finset.mul_sum, mul_comm]

theorem preserve_bags (h : Legal M) (b : Bag x) : Bag (M *ᵥ x) := by
  obtain ⟨j, hj⟩ := locate b
  obtain ⟨i, hi⟩ := locate (h j)
  have hn (k l : ι) : 0 ≤ M k l * x l := mul_nonneg ((h l).1 k) (b.1 l)
  refine ⟨fun k => Finset.sum_nonneg (fun l _ => hn k l), fun g => ?_⟩
  have hg : 0 < (M *ᵥ x) i := lt_of_lt_of_le (mul_pos hi hj)
    (Finset.single_le_sum (fun l _ => hn i l) (Finset.mem_univ j))
  exact hg.ne' (congrFun g i)

theorem high_enough [Nonempty ι] (M : ArrayZ ι) (h : Col ι) (pos : ∀ i, 0 < h i) :
    ∃ n : ℤ, 0 < n ∧ ∀ i j, 0 < (M + n • pad h) i j := by
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (ι × ι))
    (fun z => |M z.1 z.2|) Finset.univ_nonempty
  let n := |M p.1 p.2| + 1
  have ng : 0 < n := by exact add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  refine ⟨n, ng, ?_⟩
  intro i j
  have he : |M i j| < n := lt_of_le_of_lt (hp (i, j) (Finset.mem_univ _)) (lt_add_one _)
  have ho : n ≤ n * h i := le_mul_of_one_le_right ng.le (pos i)
  change 0 < M i j + n * h i
  have := neg_le_abs (M i j)
  omega

omit [Fintype ι] in
theorem positive_legal (h : ∀ i j, 0 < M i j) : Legal M := by
  intro j
  exact ⟨fun i => (h i j).le, fun g => (h j j).ne' (congrFun g j)⟩

variable [DecidableEq ι]

theorem check_on_bags {A B : ArrayZ ι} :
    (∀ x, Bag x → A *ᵥ x = B *ᵥ x) ↔ A = B := by
  constructor
  · intro h
    ext i j
    have e := h (piece j) (piece_bag j)
    rw [piece, mulVec_single_one, mulVec_single_one] at e
    exact congrFun e i
  · rintro rfl x _
    rfl

theorem commutes_at_once :
    (∀ x, Bag x → M *ᵥ (P *ᵥ x) = P *ᵥ (M *ᵥ x)) ↔ M * P = P * M := by
  simp only [mulVec_mulVec, check_on_bags]

theorem pad_commutes (s : Binary P) (h : Col ι) (e : P *ᵥ h = h + h) :
    pad h * P = P * pad h := by
  apply commutes_at_once.mp
  intro z _
  rw [pad_action, pad_action, size_split s, mulVec_smul, e, smul_add, two_mul, add_smul]

omit [DecidableEq ι] in
theorem neutral_pad {G : Type} [AddCommGroup G] (q : Col ι →+ G)
    (ok : ∀ z, q (P *ᵥ z) = q z) (h : Col ι) (e : P *ᵥ h = h + h) :
    ∀ z, q (pad h *ᵥ z) = 0 := by
  have t : q h + q h = q h := by rw [← map_add, ← e, ok]
  have v : q h = 0 := add_left_cancel (t.trans (add_zero _).symm)
  intro z
  rw [pad_action, map_zsmul, v, smul_zero]

theorem repair [Nonempty ι] {G : Type} [AddCommGroup G] (s : Sheet P) (q : Col ι →+ G)
    (ok : ∀ z, q (P *ᵥ z) = q z) (c : M * P = P * M) :
    ∃ N : ArrayZ ι, (∀ i j, 0 < N i j) ∧ N * P = P * N ∧
      ∀ z, q (N *ᵥ z) = q (M *ᵥ z) := by
  obtain ⟨h, hp, e⟩ := positive_column s
  obtain ⟨n, _, nh⟩ := high_enough M h hp
  refine ⟨M + n • pad h, nh, ?_, ?_⟩
  · rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, c, pad_commutes s.two _ e]
  intro z
  rw [add_mulVec, smul_mulVec, map_add, map_zsmul, neutral_pad q ok h e, smul_zero, add_zero]

end SplitArithmetic
