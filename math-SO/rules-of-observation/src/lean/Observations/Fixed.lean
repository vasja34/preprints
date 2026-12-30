import Observations.Selection

/-! An observer can check either projected pattern using only the given
bits. The proof never assumes that unqueried addresses are disclosed. -/
namespace Observations.Trials
open Handle

variable {H : List Handle} {s : Device}

theorem matches_first (h : Legal s) (p : Enough H)
    (w : agrees H (query s) firstLine) : Law s := by
  have z := (sign_rules _).mp h
  have shared (b : lm ∈ H ∨ rp ∈ H) : uu s - dd s = ww s + dd s := by
    rcases b with b | b
    · have r := w lm b
      simp [incidence h,hits,loc,meets_yes,meets_no,firstLine,lr] at r
      omega
    have r := w rp b
    simp [incidence h,hits,loc,meets_yes,meets_no,firstLine,lr] at r
    omega
  apply sufficient_law
  unfold Aligned
  rcases enough_first p with ⟨b,c⟩|⟨u,v,c⟩
  · have a := shared b
    rcases c with (c|c)|⟨u,v⟩
    · have r := w mp c
      simp [incidence h,hits,loc,meets_yes,meets_no,firstLine,lmHit] at r
      omega
    · have r := w mm c
      simp [incidence h,hits,loc,meets_yes,meets_no,firstLine,mr] at r
      omega
    have l := w lp u
    have r := w rm v
    simp [incidence h,hits,loc,meets_yes,meets_no,firstLine,lmHit,mr] at l r
    omega
  have l := w lp u
  have r := w rm v
  simp [incidence h,hits,loc,meets_yes,meets_no,firstLine,lmHit,mr] at l r
  rcases c with c|c
  · have a := w mp c
    simp [incidence h,hits,loc,meets_yes,meets_no,firstLine,lmHit] at a
    omega
  have a := w mm c
  simp [incidence h,hits,loc,meets_yes,meets_no,firstLine,mr] at a
  omega

theorem matches_second (h : Legal s) (p : Enough H)
    (w : agrees H (query s) secondLine) : Law s := by
  have z := (sign_rules _).mp h
  have shared (b : rm ∈ H ∨ lp ∈ H) : ww s - dd s = uu s + dd s := by
    rcases b with b | b
    · have r := w rm b
      simp [incidence h,hits,loc,meets_yes,meets_no,secondLine,lr] at r
      omega
    have r := w lp b
    simp [incidence h,hits,loc,meets_yes,meets_no,secondLine,lr] at r
    omega
  apply sufficient_law
  unfold Aligned
  rcases enough_second p with ⟨b,c⟩|⟨u,v,c⟩
  · have a := shared b
    rcases c with (c|c)|⟨u,v⟩
    · have r := w mp c
      simp [incidence h,hits,loc,meets_yes,meets_no,secondLine,mr] at r
      omega
    · have r := w mm c
      simp [incidence h,hits,loc,meets_yes,meets_no,secondLine,lmHit] at r
      omega
    have l := w rp u
    have r := w lm v
    simp [incidence h,hits,loc,meets_yes,meets_no,secondLine,lmHit,mr] at l r
    omega
  have l := w rp u
  have r := w lm v
  simp [incidence h,hits,loc,meets_yes,meets_no,secondLine,lmHit,mr] at l r
  rcases c with c|c
  · have a := w mp c
    simp [incidence h,hits,loc,meets_yes,meets_no,secondLine,mr] at a
    omega
  have a := w mm c
  simp [incidence h,hits,loc,meets_yes,meets_no,secondLine,lmHit] at a
  omega

theorem fixed_verdict (h : Legal s) (p : Enough H) :
    checkFixed H (H.map (query s)) = true ↔ Law s := by
  simp only [checkFixed,decide_eq_true_eq,fixed_match]
  constructor
  · exact fun v => v.elim (matches_first h p) (matches_second h p)
  intro g
  rcases true_replies h g with e|e
  · exact .inl fun i _ => congrFun e i
  exact .inr fun i _ => congrFun e i

end Observations.Trials
