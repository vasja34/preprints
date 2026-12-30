import Observations.TermDevice

/-! Recover the law directly from the six outputs, without assuming
a characterization of families of unobserved records. -/
namespace Observations.Trials
open Signed Handle

def AllEven (s : Device) := ∀ h, Even (query s h)

variable {s : Device}

theorem meets_self (x : Int) : meets x x = true := (meets_yes _ _).mpr rfl

theorem law_points (p : Law s) : AllEven s := fun g => p _ (cut_point (output s g))

theorem cover_middle {a b : Bool} (p : Even (a,true,b)) : a = true ∨ b = true := by
  cases a <;> cases b <;> simp [Even] at *

theorem cover_left {a b : Bool} (p : Even (true,a,b)) : a = true ∨ b = true := by
  cases a <;> cases b <;> simp [Even] at *

set_option maxHeartbeats 800000 in
theorem positions (h : Legal s) (f : AllEven s) : Aligned s := by
  have z := (sign_rules _).mp h
  have x := f mp
  have y := f mm
  have g := f lp
  have l := f lm
  simp [incidence h,hits,loc,meets_self] at x y g l
  have a := cover_middle x
  have b := cover_middle y
  have u := cover_left g
  have w := cover_left l
  simp [meets_yes] at a b u w
  unfold Aligned
  omega

theorem triangle_even (a b c : Bool) :
    Even (xor a b,xor a c,xor b c) ∧ Even (xor b c,xor a c,xor a b) := by
  cases a <;> cases b <;> cases c <;> simp [Even]

theorem sufficient_law (p : Aligned s) : Law s := by
  intro q h
  have g (a b) (e : loc s a = loc s b) : q (output s a) = q (output s b) :=
    h _ _ ((weight_iff _ _).mpr (by rw [location,location,e]))
  rw [record]
  rcases p with ⟨i,j⟩|⟨i,j⟩
  · rw [g lp mp (by simp only [loc]; omega),g lm rp (by simp only [loc]; omega),
        g rm mm (by simp only [loc]; omega)]
    exact (triangle_even _ _ _).1
  rw [g lp rm (by simp only [loc]; omega),g lm mm (by simp only [loc]; omega),
      g rp mp (by simp only [loc]; omega)]
  exact (triangle_even _ _ _).2

theorem singleton_law (h : Legal s) : Law s ↔ AllEven s :=
  ⟨law_points,fun f => sufficient_law (positions h f)⟩

theorem law_iff (h : Legal s) : Law s ↔ Aligned s :=
  ⟨fun f => positions h (law_points f),sufficient_law⟩

def firstLine : Handle → Reply
  | lp | mp => lmHit
  | lm | rp => lr
  | mm | rm => mr

def secondLine : Handle → Reply
  | lp | rm => lr
  | lm | mm => lmHit
  | mp | rp => mr

theorem true_replies (h : Legal s) (p : Law s) : query s = firstLine ∨ query s = secondLine := by
  have z := (sign_rules _).mp h
  rcases (law_iff h).mp p with ⟨a,b⟩|⟨a,b⟩
  · left
    funext i
    cases i <;> simp [incidence h,hits,loc,meets_yes,meets_no,firstLine,lmHit,lr,mr] <;> omega
  right
  funext i
  cases i <;> simp [incidence h,hits,loc,meets_yes,meets_no,secondLine,lmHit,lr,mr] <;> omega

theorem route_cases (f : Handle → Reply) : route f = true ↔
    (f mp = lmHit ∧ f rp = lr) ∨ (f mp = mr ∧ f lp = lr) := by
  unfold route
  by_cases l : f mp = lmHit
  · simp [l,show lmHit ≠ mr by decide]
  simp [l]

theorem feedback (h : Legal s) : route (query s) = true ↔ Law s := by
  constructor
  · intro p
    have z := (sign_rules _).mp h
    apply sufficient_law
    have e := (route_cases _).mp p
    simp [incidence h,hits,loc,meets_yes,meets_no,lmHit,lr,mr] at e
    unfold Aligned
    omega
  intro p
  rcases true_replies h p with e|e <;> rw [e] <;> decide

end Observations.Trials
