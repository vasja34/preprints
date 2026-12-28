module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace HiddenBoxes

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]

/-- Intersecting with an additional test cannot increase a rank increment. -/
theorem increment (A B Y : L) (h : A ≤ B) :
    0 ≤ val (B ⊓ Y) - val (A ⊓ Y) ∧
    val (B ⊓ Y) - val (A ⊓ Y) ≤ val B - val A := by
  have hi := strict.monotone (inf_le_inf_right Y h)
  have hj := strict.monotone (sup_le_sup_right h Y)
  exact ⟨sub_nonneg.mpr hi,by linarith [val_sup_add_val_inf B Y, val_sup_add_val_inf A Y]⟩

theorem reference (U A B C : L) :
    val U - ((val U - val (U ⊓ A)) + (val U - val (U ⊓ B)) +
    (val U - val (U ⊓ C))) ≤ val (A ⊓ B ⊓ C) := by
  have h := (increment (U ⊓ A) U B inf_le_left).2
  have k := (increment (U ⊓ A ⊓ B) U C (inf_le_left.trans inf_le_left)).2
  have j : U ⊓ A ⊓ B ⊓ C ≤ A ⊓ B ⊓ C :=
    inf_le_inf_right _ (inf_le_inf_right _ inf_le_right)
  linarith [strict.monotone j]

theorem pair_complement (A B : L) (h : val A = 1/2) (k : val B = 1/2)
    (hm : A ⊓ B = ⊥) (ht : totalRank L = 1) : A ⊔ B = ⊤ := by
  have eq := val_sup_add_val_inf A B
  rw [hm,CompleteRankLattice.val_bot] at eq
  by_contra hn
  have hh := strict (lt_of_le_of_ne (le_top : A ⊔ B ≤ ⊤) hn)
  unfold totalRank at ht
  linarith

/-- A half-rank gate between its two endpoint bands. -/
def gate (A : L) (low high : Prop) [Decidable low] [Decidable high] : L :=
  if high then ⊤ else if low then A else ⊥

def bitValue (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

theorem exclusions (A B C : L) (ab : A ⊓ B = ⊥) (ac : A ⊓ C = ⊥)
    (bc : B ⊓ C = ⊥) (ha : val A = 1/2) (hb : val B = 1/2)
    (hc : val C = 1/2) (ht : totalRank L = 1)
    (p q r u v w : Bool) (hp : u → p) (hq : v → q) (hr : w → r) :
    2*val (gate A p u ⊓ gate B q v ⊓ gate C r w) =
      bitValue p*bitValue v*bitValue w + bitValue u*bitValue q*bitValue w +
      bitValue u*bitValue v*bitValue r - bitValue u*bitValue v*bitValue w := by
  unfold totalRank at ht
  cases u <;> cases v <;> cases w <;>
    cases p <;> cases q <;> cases r <;>
    norm_num [gate,bitValue,ab,ac,bc,ha,hb,hc,ht,CompleteRankLattice.val_bot] at *

theorem sector_identity (l m n a b c : ℝ) :
    a*b*c + ((l-a)*b*c + a*(m-b)*c + a*b*(n-c))/2 =
        (l*b*c+a*m*c+a*b*n-a*b*c)/2 := by ring

end HiddenBoxes
