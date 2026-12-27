module

public import FourChannels.Boundaries

@[expose] public section
noncomputable section

/-! Exact support without positivity. The trace gives one nonzero entry.
Repeating it makes the common all-equal entry invertible. -/

namespace FourChannels
open Quad

def active {D : Type} (T : Table D) (x : Quad D) := T x ≠ 0

def Invariant {W : Type} (U : Table W) : Prop := ∀ x y, Same x y → U x = U y

theorem invariant_zero {W : Type} {U : Table W} :
    PatternError U 0 ↔ Invariant U := by
  simp [PatternError,Invariant,sub_eq_zero]

theorem invariant_all {W : Type} {U : Table W} :
    (∀ p, Covariant U p) ↔ Invariant U := by
  constructor
  · intro h x y e
    obtain ⟨p,rfl⟩ := e.extend
    exact (h p x).symm
  · intro h p x
    exact h _ _ (by simp [Same,Quad.map])

theorem tick_patterns {d : ℕ} [NeZero d] {T : Table (Fin d)} (hd : 2 ≤ d) :
    Passes T ↔ AllPatterns T 0 := by
  constructor
  · intro h
    simpa only [mul_zero] using from_tick hd le_rfl (Covariant.exact h)
  · intro h
    exact invariant_all.mpr (invariant_zero.mp h) (tick d)

variable {D : Type} {T : Table D} {z w : D}

structure Flat (T : Table D) (z : D) : Prop where
  nonzero : T (.const z) ≠ 0
  binary : ∀ x, T x = 0 ∨ T x = T (.const z)
  pairs : PairRule (active T)

theorem diagonal_witness [Fintype D] [DecidableEq D] (ht : TP T) (z : D) :
    ∃ x, T x ≠ 0 := by
  have e : ∑ a, T ⟨a,a,z,z⟩ ≠ 0 := by rw [ht z z]; simp
  obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
  exact ⟨_,ha⟩

theorem flat_from_pairs (z : D) (t : ∃ x, T x ≠ 0) (h : Invariant (square T)) : Flat T z := by
  have v (x : Quad D) : T x = 0 ∨ T x = T (.const z) := by
    have e := h (x.zip x) (x.zip (.const z)) (by simp [Same,zip,Quad.const,diag])
    rw [square_zip,square_zip] at e
    by_cases hx : T x = 0
    · exact Or.inl hx
    · exact Or.inr (mul_left_cancel₀ hx e)
  obtain ⟨x,hx⟩ := t
  refine ⟨by rwa [← (v x).resolve_left hx],v,?_⟩
  intro a b c d he
  have e := h _ _ he
  rw [square_zip,square_zip] at e
  exact (mul_ne_zero_iff (a := T a) (b := T b)).symm.trans
    ((not_congr (congrArg (· = 0) e).to_iff).trans mul_ne_zero_iff)

theorem flat_from_cube (z : D) (t : ∃ x, T x ≠ 0) (h : Invariant (cube T)) : Flat T z := by
  obtain ⟨x,hx⟩ := t
  let c := Quad.const z
  have hn : T c ≠ 0 := by
    intro e
    have v := h (x.zip (x.zip x)) (x.zip (x.zip c)) (by simp [Same,zip,c,Quad.const,diag])
    simp [e,hx] at v
  apply flat_from_pairs z ⟨x,hx⟩
  intro a b e
  have v := h ((a.map Prod.fst).zip ((a.map Prod.snd).zip c))
    ((b.map Prod.fst).zip ((b.map Prod.snd).zip c))
    (by simpa [Same,zip,Quad.map,c,Quad.const,diag,Prod.ext_iff] using e)
  rw [cube_zip,cube_zip] at v
  exact mul_right_cancel₀ hn v

namespace Flat
variable (h : Flat T z)
include h

theorem value {x : Quad D} (hx : active T x) : T x = T (.const z) :=
  (h.binary x).resolve_left hx

theorem same {x y : Quad D} (e : Same x y) : active T x ↔ active T y := by
  simpa using h.pairs x x y y (by simpa [Same,zip] using e)

theorem equal_letter (a : D) : active T (.const a) :=
  (h.same (x := .const a) (y := .const z) (by simp [Same,Quad.const,diag])).mpr h.nonzero

theorem off_trace [Fintype D] [DecidableEq D] (ht : TP T)
    (a i j : D) (hne : i ≠ j) : ¬ active T ⟨a,a,i,j⟩ := by
  classical
  intro e
  let f (u : D) := active T ⟨u,u,i,j⟩
  let A := Finset.univ.filter f
  have ha : 0 < A.card := Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
  have hv : (∑ u, T ⟨u,u,i,j⟩) = (A.card : ℂ) * T (.const z) := by
    have k (u : D) : T ⟨u,u,i,j⟩ = if f u then T (.const z) else 0 := by
      split
      · exact h.value ‹_›
      · exact not_not.mp ‹_›
    simp_rw [k]
    rw [← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul]
  have m : (A.card : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  exact mul_ne_zero m h.nonzero (hv.symm.trans (by simpa [hne] using ht i j))

theorem coarser {x y : Quad D} (hx : active T x) (e : Same (x.zip x) (x.zip y)) :
    active T y := ((h.pairs _ _ _ _ e).mp ⟨hx,hx⟩).2

theorem diagonal_contrast {a i : D} (hn : z ≠ w) (ha : a ≠ i) :
    active T (.diag a i) ↔ active T (.diag z w) :=
  h.same (by simp [Same,diag,hn,ha])

end Flat

def NoFour {D : Type} (T : Table D) :=
  ∀ x y, Apart (x.zip y) → ¬ (active T x ∧ active T y)

theorem no_four_square [Fintype D] [DecidableEq D] (h : Flat T z) (ht : TP T)
    {v : D} (hzw : z ≠ w) (hzv : z ≠ v) (hwv : w ≠ v) : NoFour T := by
  intro x y e u
  have ha : Apart ((Quad.mk z z w v).zip ⟨w,v,z,z⟩) := by simp [Apart,zip,hzw,hzv,hwv]
  exact h.off_trace ht z w v hwv ((h.pairs _ _ _ _ (e.same ha)).mp u).1

theorem no_four_cube [Fintype D] [DecidableEq D] (h : Flat T z) (ht : TP T)
    (hzw : z ≠ w) (p : Invariant (cube T)) : NoFour T := by
  intro x y e u
  have ha : Apart ((Quad.mk z z z w).zip ((Quad.mk z z w z).zip ⟨z,w,z,z⟩)) := by
    simp [Apart,zip,hzw,Ne.symm hzw]
  have he : Apart (x.zip (y.zip (.const z))) := by simpa [Apart,zip,Quad.const,diag] using e
  have g := p _ _ (he.same ha)
  have hv : T ⟨z,z,z,w⟩ = 0 := not_not.mp (h.off_trace ht z z w hzw)
  rw [cube_zip,cube_zip,hv,zero_mul,zero_mul] at g
  exact mul_ne_zero (mul_ne_zero u.1 u.2) h.nonzero g

end FourChannels
