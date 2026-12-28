module

public import CommonFactors.Rank

@[expose] public section
noncomputable section
namespace CommonFactors

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]


/-- A measured discrepancy at a selected endpoint, restricted to the common core. -/
theorem endpoint (K W X Y : L) (p s e : ℝ) (h : K ≤ W)
    (hy : val (W ⊓ Y) = p*s) (hx : val (W ⊓ X) = p*s)
    (joint : val (W ⊓ Y ⊓ X) = p*(s-e)) :
    loss (K ⊓ Y) X ≤ p*e ∧ loss (K ⊓ X) Y ≤ p*e := by
  constructor
  · refine (smaller _ (W ⊓ Y) X (inf_le_inf_right Y h)).trans ?_
    unfold loss
    rw [hy, joint]
    linarith
  · refine (smaller _ (W ⊓ X) Y (inf_le_inf_right X h)).trans ?_
    unfold loss
    rw [hx,inf_right_comm,joint]
    linarith

def jointCut (K Y X : L) (xs : List L) : L := impose (K ⊓ Y ⊓ X) xs

theorem joint_below (K Y X : L) (xs : List L) :
    jointCut K Y X xs ≤ K ⊓ Y ∧ jointCut K Y X xs ≤ K ⊓ X := by
  have j := included (K ⊓ Y ⊓ X) xs
  exact ⟨j.trans inf_le_left, j.trans (inf_le_inf_right X inf_le_left)⟩

theorem common_loss (K Y X : L) (xs : List L) (c : ℝ)
    (hc : ∀ x ∈ X :: xs, loss (K ⊓ Y) x ≤ c) :
    val (K ⊓ Y) - val (jointCut K Y X xs) ≤ ((xs.length : ℝ)+1)*c := by
  simpa only [jointCut,impose,List.length_cons,Nat.cast_add,Nat.cast_one] using
    charge (K ⊓ Y) (X :: xs) c hc

/-- Force the common axis first, then every moving axis except the first. -/
theorem first_loss (K Y X : L) (xs : List L) (c : ℝ)
    (hc : loss (K ⊓ X) Y ≤ c) (hs : ∀ x ∈ xs, loss (K ⊓ Y) x ≤ c) :
    val (K ⊓ X) - val (jointCut K Y X xs) ≤ ((xs.length : ℝ)+1)*c := by
  have ht := charge (K ⊓ Y ⊓ X) xs c (fun x hx =>
     (smaller _ (K ⊓ Y) x inf_le_left).trans (hs x hx))
  unfold loss at hc
  rw [inf_right_comm] at hc
  unfold jointCut
  linarith

/-- Discarding one common piece imposes a monotone deficit along the other axis. -/
theorem increasing_deficit (K W A B : L) (h : K ≤ W) (hab : A ≤ B) :
    val (W ⊓ A) - val (K ⊓ A) ≤ val (W ⊓ B) - val (K ⊓ B) := by
  have m := smaller (W ⊓ A) (W ⊓ B) K (inf_le_inf_left W hab)
  unfold loss at m
  rwa [inf_right_comm, inf_right_comm W B K, inf_eq_right.mpr h] at m

theorem terminal_deficit (K W A : L) (h : K ≤ W) :
    val (W ⊓ A) - val (K ⊓ A) ≤ val W - val K :=
  test_cost K W A h

/-- The first endpoint is charged in the first moving coordinate.
The other endpoint is charged in the common coordinate. -/
theorem strip (K Ys Yt Xs T : L) (cs ct : ℝ) (Dt : L)
    (covered : Dt ≤ T) (core : Dt ≤ K)
    (first : val (K ⊓ Xs) - val (K ⊓ Ys) ≤ cs)
    (last : val (K ⊓ Yt) - val Dt ≤ ct) :
    val (K ⊓ Yt) - val (K ⊓ Ys) ≤ loss T Xs + cs + ct := by
  have h := smaller Dt T Xs covered
  have j := strict.monotone (inf_le_inf_right Xs core)
  unfold loss at *
  linarith

theorem priced_strip (K Ys Yt Xs Xt T : L) (xs xt : List L)
    (cs ct : ℝ)
    (covered : jointCut K Yt Xt xt ≤ T)
    (first : loss (K ⊓ Xs) Ys ≤ cs) (others : ∀ x ∈ xs, loss (K ⊓ Ys) x ≤ cs)
    (last : ∀ x ∈ Xt :: xt, loss (K ⊓ Yt) x ≤ ct) :
    val (K ⊓ Yt) - val (K ⊓ Ys) ≤ loss T Xs +
      ((xs.length : ℝ)+1)*cs + ((xt.length : ℝ)+1)*ct := by
  apply strip _ _ _ _ _ _ _ _ covered
    ((joint_below K Yt Xt xt).1.trans inf_le_left) _ (common_loss _ _ _ _ ct last)
  exact (sub_le_sub_left (strict.monotone (joint_below K Ys Xs xs).1) _).trans
    (first_loss K Ys Xs xs cs first others)

/-- Rank lost after changes of one copied column in each of several versions. -/
theorem replacement (W : L) (others : List L) (cost : ℝ)
    (h : ∀ X ∈ others, loss W X ≤ cost) :
    val W - val (impose W others) ≤ (others.length : ℝ)*cost :=
  charge W others cost h

/-- Charge only the right endpoint. The left comparison is made on
the first moving axis itself, rather than on the common axis. -/
theorem right_strip (K Xs Xt Yt T : L) (xt : List L) (ct : ℝ)
    (covered : jointCut K Yt Xt xt ≤ T)
    (first : loss (K ⊓ Xt) Yt ≤ ct)
    (others : ∀ x ∈ xt, loss (K ⊓ Yt) x ≤ ct) :
    val (K ⊓ Xt) - val (K ⊓ Xs) ≤
      loss T Xs + ((xt.length : ℝ)+1)*ct := by
  have charge_t := first_loss K Yt Xt xt ct first others
  have loss_t := smaller (jointCut K Yt Xt xt) T Xs covered
  have left := strict.monotone (inf_le_inf_right Xs
    ((joint_below K Yt Xt xt).1.trans inf_le_left))
  unfold loss at loss_t ⊢
  linarith

/-- Applied to a fixed core, this requires no agreement at the left endpoint. -/
theorem right_exact (K Xs Xt Yt T : L) (xt : List L)
    (covered : jointCut K Yt Xt xt ≤ T)
    (first : loss (K ⊓ Xt) Yt ≤ 0)
    (others : ∀ x ∈ xt, loss (K ⊓ Yt) x ≤ 0) :
    val (K ⊓ Xt) - val (K ⊓ Xs) ≤ loss T Xs := by
  simpa only [mul_zero,add_zero] using right_strip K Xs Xt Yt T xt 0 covered first others

end CommonFactors
