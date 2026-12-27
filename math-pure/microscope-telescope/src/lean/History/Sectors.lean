module

public import History.Frame

@[expose] public section

/-! Reorganise a symmetric table into three shapes of four-dimensional
blocks. The entries in a block have equal weight within that block. -/
namespace History
noncomputable section
open Level

inductive Sector where
  | pairs | ordinary | tilted
  deriving DecidableEq, Fintype
open Sector

theorem sum_sectors (f : Sector → ℝ) :
    ∑ i, f i = f pairs + f ordinary + f tilted := by
  have h : (Finset.univ : Finset Sector) = {pairs,ordinary,tilted} := by decide
  rw [h]
  simp [add_assoc]

abbrev Tile := Sector × Bool × Bool × Bool
def innerLevel (i : Bool) := if i then high else middle
def tileWeight (w : Weights) (s : Tile) :=
  let i := innerLevel s.2.1
  let j := innerLevel s.2.2.1
  let k := innerLevel s.2.2.2
  if s.1 = pairs then atom w i j outside / 2 else atom w i j k / 2

def tally (f : Level → Level → Level → Bool) (s : Tile) : ℕ :=
  let i := innerLevel s.2.1
  let j := innerLevel s.2.2.1
  let k := innerLevel s.2.2.2
  if s.1 = pairs then
    (f outside outside outside).toNat + (f i outside j).toNat +
      (f i j outside).toNat + (f outside j i).toNat
  else
    (f j outside outside).toNat + (f outside outside j).toNat +
      (f outside j outside).toNat + (f i j k).toNat

def tallyBox (a b c : Level → Bool) :=
  tally (fun i j k => a i && b j && c k)

variable {p t : ℝ} {w : Weights} (law : Joint p t w)
include law

theorem sector_masses (f : Sector → ℝ) :
    ∑ s, tileWeight w s * f s.1 = (f pairs + f ordinary + f tilted) / 12 := by
  simp only [Fintype.sum_prod_type,sum_sectors,Fintype.sum_bool,tileWeight,innerLevel,
    atom, ite_true,Bool.false_eq_true,ite_false, show ordinary ≠ pairs by decide,
    show tilted ≠ pairs by decide]
  linarith only [congrArg (· * f pairs) (pair_only law),congrArg (· * (f ordinary + f tilted)) law.low]

theorem tile_total : ∑ s, tileWeight w s = 1/4 := by
  have h := sector_masses law (fun _ => 1)
  norm_num at h
  exact h

theorem recovered_weights :
    w.ooo = 1/12 ∧ w.oom = w.mmm + 2*w.mmh + w.mhh ∧
    w.ooh = w.mmh + 2*w.mhh + w.hhh := by
  have h := volume_halves law
  have m := h (fun i => decide (i = middle)) false false
  have k := h (fun i => decide (i = high)) false false
  have o := h (fun i => decide (i = outside)) false false
  simp [volume,sum_levels,atom,side,central] at m k o
  exact ⟨by linarith [pair_only law],by linarith,by linarith⟩

set_option maxHeartbeats 800000 in
theorem recover_atoms (f : Level → Level → Level → Bool) :
    ∑ s, tileWeight w s * (tally f s : ℝ) =
    ∑ i, ∑ j, ∑ k, atom w i j k * ((f i j k).toNat : ℝ) := by
  obtain ⟨o,m,h⟩ := recovered_weights law
  have empty : w.ooo = w.omm + 2*w.omh + w.ohh := o.trans (pair_only law).symm
  simp only [Fintype.sum_prod_type,sum_sectors,Fintype.sum_bool,tileWeight,tally,innerLevel,
    atom, ite_true,Bool.false_eq_true,ite_false, show ordinary ≠ pairs by decide,
    show tilted ≠ pairs by decide,sum_levels,Nat.cast_add,empty,m,h]
  ring

theorem recover_box (a b c : Level → Bool) :
    ∑ s, tileWeight w s * (tallyBox a b c s : ℝ) = volume w a b c := by
  rw [tallyBox, recover_atoms law]
  unfold volume
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  cases a i && b j && c k <;> simp

end
end History
