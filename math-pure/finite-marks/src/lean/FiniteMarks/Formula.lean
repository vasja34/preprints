module

public import FiniteMarks.Faces

@[expose] public section
noncomputable section
namespace FiniteMarks

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]

def gap (A B : L) := val (A ⊔ B) - val (A ⊓ B)

def cost (k rankSum : ℝ) (X U : L) := k*rankSum - val (X ⊔ U)

theorem monotone_gain {A B : L} (h : A ≤ B) (C : L) :
    val (B ⊔ C) - val (A ⊔ C) ≤ val B - val A := by
  linarith [val_sup_add_val_inf A C, val_sup_add_val_inf B C,
    strict.monotone (inf_le_inf_right C h)]

theorem join_distance (X Y U : L) :
    |val (X ⊔ U) - val (Y ⊔ U)| ≤ gap X Y := by
  have hx : val (X ⊔ U) ≤ val (X ⊔ Y ⊔ U) := strict.monotone
    (sup_le_sup_right le_sup_left U)
  have hy : val (Y ⊔ U) ≤ val (X ⊔ Y ⊔ U) := strict.monotone
    (sup_le_sup_right le_sup_right U)
  have a := monotone_gain (show X ≤ X ⊔ Y from le_sup_left) U
  have b := monotone_gain (show Y ≤ X ⊔ Y from le_sup_right) U
  rw [gap,abs_le]
  constructor <;> linarith [strict.monotone (inf_le_left (a:=X) (b:=Y)),
    strict.monotone (inf_le_right (a:=X) (b:=Y))]

theorem single_input {M : Type*} [CompleteRankLattice M] (A B V : M) (X Y U : L) {k : ℝ}
    (hk : 0 ≤ k) (h : gap X Y ≤ k * gap A B) :
    |cost k (val (A ⊔ V)) X U - cost k (val (B ⊔ V)) Y U| ≤ 2*k*gap A B := by
  have a := abs_le.mp (join_distance A B V)
  have b := abs_le.mp (join_distance X Y U)
  rw [abs_le]
  unfold cost
  constructor <;> linarith [mul_le_mul_of_nonneg_left a.1 hk,
    mul_le_mul_of_nonneg_left a.2 hk]

theorem intersection_loss (X U : L) {k x u meet join : ℝ} (a : val X = k*x) (b : val U = k*u)
    (modular : join + meet = x+u) : cost k join X U = val (X ⊓ U) - k*meet := by
  unfold cost
  linarith [val_sup_add_val_inf X U, congrArg (fun z : ℝ => k*z) modular]

theorem piece_gain {X U common fresh : L} (a : common ≤ X ⊓ U)
    (b : fresh ≤ X ⊓ U) (sep : common ⊓ fresh = ⊥)
    {k meet t r : ℝ} (hc : val common = k*meet) (hf : val fresh = k*t*r) :
    k*t*r ≤ val (X ⊓ U) - k*meet := by
  have w := val_sup_add_val_inf common fresh
  rw [sep,CompleteRankLattice.val_bot] at w
  linarith [strict.monotone (sup_le a b)]

theorem no_growth {old new axis piece rest : L}
    (unchanged : rest ≤ old ⊓ axis) (split : new ⊓ axis = piece ⊔ rest) (unit : piece = ⊥) :
    val (new ⊓ axis) ≤ val (old ⊓ axis) := by
  rw [split,unit,bot_sup_eq]
  exact strict.monotone unchanged

theorem stack_bound {k a r first visible joint large : ℝ}
    (project : large ≤ visible + (k*a-first)) (total : joint = first+large) :
    k*r-visible ≤ k*(a+r)-joint := by linarith

theorem expose_factor {ι : Type*} (s : Finset ι) (pay : ι → ℝ) {cap : ℝ}
    (positive : ∀ i ∈ s, 0 ≤ pay i) (budget : ∑ i ∈ s, pay i ≤ cap) {j : ι}
    (member : j ∈ s) : pay j ≤ cap :=
  (Finset.single_le_sum positive member).trans budget

end FiniteMarks
