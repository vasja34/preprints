module

public import FlagResolution.Charts

/-! # Single ranks of the exceptional triple -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window.Cross
open Module

variable (K : Type) [Field K]

theorem size_b (j : Sign) :
    finrank K (B K j) = match j with | .low => 3 | .mid => 2 | .high => 1 := by
  cases j
  case' low => apply chart (fun u : K × K × K => (u.1,0,u.2.1,u.2.2)) (fun v => (v.1,v.2.2.1,v.2.2.2))
  case' mid => apply chart (fun u : K × K => (u.1,0,u.2,0)) (fun v => (v.1,v.2.2.1))
  case' high => apply chart (fun u : K => (u,0,u,0)) (fun v => (v.1))
  all_goals first
    | simp [Module.finrank_prod]; done
    | intros; simp; done
    | rintro ⟨a,b,c,d⟩; simp [B,LinearMap.mem_ker,equations,sub_eq_zero]; grind

theorem size_c (j : Sign) :
    finrank K (C K j) = match j with | .low => 3 | .mid => 2 | .high => 1 := by
  cases j
  case' low => apply chart (fun u : K × K × K => (u.1,u.2.1,0,u.2.2)) (fun v => (v.1,v.2.1,v.2.2.2))
  case' mid => apply chart (fun u : K × K => (u.1,u.2,0,u.1)) (fun v => (v.1,v.2.1))
  case' high => apply chart (fun u : K => (u,u,0,u)) (fun v => (v.1))
  all_goals first
    | simp [Module.finrank_prod]; done
    | intros; simp; done
    | rintro ⟨a,b,c,d⟩; simp [C,LinearMap.mem_ker,equations,sub_eq_zero]; grind

def share (W : Submodule K (Four K)) := ((finrank K W:ℤ):ℝ)/finrank K (Four K)

theorem singles {h : ℝ} (p : 0 < h) (i : Sign) :
    (witness K p).read (.A (pt h i)) = axis (1/4) i ∧
    (witness K p).read (.B (pt h i)) = axis (1/4) i ∧
    (witness K p).read (.C (pt h i)) = axis (1/4) i := by
  change share K (sectionAt (A K) h (pt h i)) = _ ∧
    share K (sectionAt (B K) h (pt h i)) = _ ∧ share K (sectionAt (C K) h (pt h i)) = _
  rw [section_eq (A K) p,section_eq (B K) p,section_eq (C K) p]
  simp only [share,size_a,size_b,size_c,four]
  cases i <;> norm_num [axis]

end FlagResolution.Window.Cross
