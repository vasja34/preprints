module

public import FlagResolution.CrossAxis

/-! # All pair ranks of the exceptional triple -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window.Cross
open Module

variable (K : Type) [Field K]

def count2 : Sign → Sign → ℕ
  | .low, .low => 2
  | .low, .mid | .mid, .low => 1
  | _, _ => 0

theorem size_ab (i j : Sign) :
    finrank K (A K i ⊓ B K j : Submodule K (Four K)) = count2 i j := by
  cases i <;> cases j <;> unfold count2
  case' low.low => apply chart (fun u : K × K => (0,0,u.1,u.2)) (fun v => (v.2.2.1,v.2.2.2))
  case' low.mid => apply chart (fun u : K => (0,0,u,0)) (fun v => (v.2.2.1))
  case' mid.low => apply chart (fun u : K => (0,0,0,u)) (fun v => (v.2.2.2))
  all_goals first
    | apply vanish; intros a b c d; simp [A,B,LinearMap.mem_ker,equations,sub_eq_zero]; grind
    | simp [Module.finrank_prod]; done
    | intros; simp; done
    | rintro ⟨a,b,c,d⟩; simp [A,B,LinearMap.mem_ker,equations,sub_eq_zero]; grind

theorem size_ca (i j : Sign) :
    finrank K (C K i ⊓ A K j : Submodule K (Four K)) = count2 i j := by
  cases i <;> cases j <;> unfold count2
  case' low.low => apply chart (fun u : K × K => (0,u.1,0,u.2)) (fun v => (v.2.1,v.2.2.2))
  case' low.mid => apply chart (fun u : K => (0,0,0,u)) (fun v => (v.2.2.2))
  case' mid.low => apply chart (fun u : K => (0,u,0,0)) (fun v => (v.2.1))
  all_goals first
    | apply vanish; intros a b c d; simp [C,A,LinearMap.mem_ker,equations,sub_eq_zero]; grind
    | simp [Module.finrank_prod]; done
    | intros; simp; done
    | rintro ⟨a,b,c,d⟩; simp [C,A,LinearMap.mem_ker,equations,sub_eq_zero]; grind

theorem size_cb (i j : Sign) :
    finrank K (C K i ⊓ B K j : Submodule K (Four K)) = count2 i j := by
  cases i <;> cases j <;> unfold count2
  case' low.low => apply chart (fun u : K × K => (u.1,0,0,u.2)) (fun v => (v.1,v.2.2.2))
  case' low.mid => apply chart (fun u : K => (u,0,0,0)) (fun v => (v.1))
  case' mid.low => apply chart (fun u : K => (u,0,0,u)) (fun v => (v.1))
  all_goals first
    | apply vanish; intros a b c d; simp [C,B,LinearMap.mem_ker,equations,sub_eq_zero]; grind
    | simp [Module.finrank_prod]; done
    | intros; simp; done
    | rintro ⟨a,b,c,d⟩; simp [C,B,LinearMap.mem_ker,equations,sub_eq_zero]; grind

end FlagResolution.Window.Cross
