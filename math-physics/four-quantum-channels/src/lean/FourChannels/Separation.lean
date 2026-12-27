module

public import FourChannels.Rounding

@[expose] public section
noncomputable section

namespace FourChannels
open Quad

variable {D W : Type} {T : Table D} {L r ε s : ℝ} {k : ℕ}

def Gap (U : Table W) (P : Quad W → Prop) (r ε : ℝ) : Prop :=
  ∀ x, (P x → r + ε < ‖U x‖) ∧ (¬ P x → ‖U x‖ ≤ r)

theorem Gap.transport {U : Table W} {P : Quad W → Prop}
    (g : Gap U P r ε) (h : PatternError U ε) (x y : Quad W)
    (e : Same x y) : P x ↔ P y := by
  have v : ‖U x‖ - ‖U y‖ ≤ ε := (norm_sub_norm_le _ _).trans (h x y e)
  have w : ‖U y‖ - ‖U x‖ ≤ ε :=
    (norm_sub_norm_le _ _).trans (by rw [norm_sub_rev]; exact h x y e)
  constructor
  · intro hx
    by_contra hy
    linarith [(g x).1 hx,(g y).2 hy]
  · intro hy
    by_contra hx
    linarith [(g y).1 hy,(g x).2 hx]

def kept2 (T : Table D) (r : ℝ) (x : Quad (D × D)) : Prop :=
  kept T r (x.map Prod.fst) ∧ kept T r (x.map Prod.snd)

def kept3 (T : Table D) (r : ℝ) (x : Quad (D × D × D)) : Prop :=
  kept T r (x.map Prod.fst) ∧ kept T r (x.map fun v => v.2.1) ∧ kept T r (x.map fun v => v.2.2)

variable [Fintype D] [DecidableEq D] (h : Channel T) (u : Rounded T L r s)
include h u

theorem gap_two (b : Margins L r ε 2) : Gap (square T) (kept2 T r) r ε := by
  intro x
  rw [square, norm_mul]
  constructor
  · rintro ⟨p,q⟩
    apply b.gap.trans_le
    rw [sq]
    exact mul_le_mul (u.lower b p) (u.lower b q) (by linarith [b.positive]) (norm_nonneg _)
  · intro e
    apply le_of_not_gt
    intro f
    exact e ⟨f.trans_le (mul_le_of_le_one_right (norm_nonneg _) (h.bounded _)),
      f.trans_le (mul_le_of_le_one_left (norm_nonneg _) (h.bounded _))⟩

theorem gap_three (b : Margins L r ε 3) : Gap (cube T) (kept3 T r) r ε := by
  intro x
  rw [cube, norm_mul, norm_mul]
  constructor
  · rintro ⟨p,q,t⟩
    apply b.gap.trans_le
    rw [pow_succ, sq]
    have hl : 0 ≤ L/2 := by linarith [b.positive]
    exact mul_le_mul (mul_le_mul (u.lower b p) (u.lower b q) hl (norm_nonneg _))
      (u.lower b t) hl (by positivity)
  · intro e
    apply le_of_not_gt
    intro f
    have v := f.trans_le (mul_le_of_le_one_right (by positivity) (h.bounded _))
    exact e ⟨v.trans_le (mul_le_of_le_one_right (norm_nonneg _) (h.bounded _)),
      v.trans_le (mul_le_of_le_one_left (norm_nonneg _) (h.bounded _)),
      f.trans_le (mul_le_of_le_one_left (norm_nonneg _)
        ((mul_le_of_le_one_right (norm_nonneg _) (h.bounded _)).trans (h.bounded _)))⟩

theorem support_two (b : Margins L r ε 2) (hm : (Fintype.card D : ℝ)*r < L)
    (p : PatternError (square T) ε) {z w v : D} (hzw : z ≠ w) (hzv : z ≠ v) (hwv : w ≠ v)
    (hs : ‖T (.const z)‖ = s) : SupportRule (kept T r) := by
  have transport := (gap_two h u b).transport p
  have hh : PairRule (kept T r) := fun x y q t e => transport _ _ e
  have ht := u.trace_zero b h hm
  refine ⟨?_,hh,ht,u.corners b h,?_⟩
  · intro x
    have a := u.unique_anchor b z hs
    exact ((hh (.const z) (.const z) (.const x) (.const x)
      (by simp [Same,zip,Quad.const,diag])).mp ⟨a,a⟩).1
  · intro x y e t
    have ha : Apart ((Quad.mk z z w v).zip ⟨w,v,z,z⟩) := by
      simp [Apart, zip, hzw, hzv, hwv]
    exact ht z w v hwv ((hh _ _ _ _ (e.same ha)).mp t).1

theorem support_three (b : Margins L r ε 3) (hm : (Fintype.card D : ℝ)*r < L)
    (p : PatternError (cube T) ε) {z w : D} (hzw : z ≠ w)
    (hs : ‖T (.const z)‖ = s) : SupportRule (kept T r) := by
  have transport := (gap_three h u b).transport p
  have a := u.unique_anchor b z hs
  have hh : PairRule (kept T r) := by
    intro x y q t e
    have v := transport (x.zip (y.zip (.const z))) (q.zip (t.zip (.const z)))
      (by simpa [Same,zip,Quad.const,diag] using e)
    change (kept T r x ∧ kept T r y ∧ kept T r (.const z)) ↔
      (kept T r q ∧ kept T r t ∧ kept T r (.const z)) at v
    simpa only [and_iff_left a] using v
  have ht := u.trace_zero b h hm
  refine ⟨?_,hh,ht,u.corners b h,?_⟩
  · intro x
    exact ((hh (.const z) (.const z) (.const x) (.const x)
      (by simp [Same,zip,Quad.const,diag])).mp ⟨a,a⟩).1
  · intro x y e t
    have ha : Apart ((Quad.mk z z z w).zip ((Quad.mk z z w z).zip ⟨z,w,z,z⟩)) := by
      simp [Apart, zip, hzw, Ne.symm hzw]
    have he : Apart (x.zip (y.zip (.const z))) := by
      simpa [Apart,zip,Quad.const,diag] using e
    exact ht z z w hzw ((transport _ _ (he.same ha)).mp ⟨t.1,t.2,a⟩).1

end FourChannels
