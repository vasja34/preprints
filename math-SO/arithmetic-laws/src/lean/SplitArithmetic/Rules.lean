import SplitArithmetic.Certificates

/-! Build child matrices from unordered pairs, with a fixed writing
order for checking the finite examples. -/
namespace SplitArithmetic
open Matrix

variable {ι : Type} [DecidableEq ι] {r : ι → ι × ι}

def fork (r : ι → ι × ι) : ArrayZ ι :=
  Matrix.of fun i j => (piece (r j).1 + piece (r j).2) i

theorem fork_pair (r : ι → ι × ι) (i : ι) :
    (fork r).col i = piece (r i).1 + piece (r i).2 := rfl

def ClosedUnder (r : ι → ι × ι) (S : ι → Prop) := ∀ j, S j → S (r j).1 ∧ S (r j).2

theorem closure (h : ∀ S, ClosedUnder r S → (∃ i, S i) → ∀ j, S j) : Sheet (fork r) := by
  refine ⟨fun i => ⟨_, _, fork_pair r i⟩, fun S e a => h S ?_ e⟩
  intro j hj
  constructor
  · apply a _ j hj
    change 0 < piece (r j).1 (r j).1 + piece (r j).2 (r j).1
    rw [piece_at, ite_eq_left rfl]
    exact add_pos_of_pos_of_nonneg one_pos ((piece_bag _).1 _)
  · apply a _ j hj
    change 0 < piece (r j).1 (r j).2 + piece (r j).2 (r j).2
    rw [piece_at _ (r j).2, ite_eq_left rfl]
    exact add_pos_of_nonneg_of_pos ((piece_bag _).1 _) one_pos

variable [Fintype ι]

theorem fork_step (r : ι → ι × ι) (i : ι) :
    fork r *ᵥ piece i = piece (r i).1 + piece (r i).2 := by
  rw [piece, mulVec_single_one]
  rfl

theorem fork_relation (r : ι → ι × ι) (i : ι) :
    project (fork r) (piece i) =
      project (fork r) (piece (r i).1) + project (fork r) (piece (r i).2) := by
  rw [relations_test (fork r) i, fork_pair, map_add]

theorem fork_respects (v : ι → Plane) (h : ∀ i, v i = v (r i).1 + v (r i).2) :
    ∀ i, weights v ((fork r).col i) = weights v (piece i) := by
  intro i
  rw [fork_pair, map_add, weights_single, weights_single, weights_single, ← h]

theorem potential {v : ι → Plane} {g : ι → ℤ} {m : ℤ}
    (h : ∀ i, m ∣ (v i).2 - (g i - (g (r i).1 + g (r i).2))) :
    boundsImage (fork r) (weights v) m (weights g) := by
  intro i
  rw [weights_single, boundary, fork_step, map_sub, map_add,
    weights_single, weights_single, weights_single]
  exact h i

theorem twins {i j k : ι} (v : ι → Plane) (a : r i = (i,k)) (b : r j = (j,k)) :
    mark (fork r) (weights v) (v i - v j) := by
  refine ⟨piece i - piece j, ?_, by rw [map_sub, weights_single, weights_single]⟩
  rw [mulVec_sub, fork_step, fork_step, a, b]
  exact add_sub_add_right_eq_sub _ _ _

end SplitArithmetic
