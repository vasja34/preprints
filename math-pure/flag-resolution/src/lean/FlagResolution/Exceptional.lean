module

public import FlagResolution.CrossPairs

/-! # Checking the twenty-seven triples and the exceptional row -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window

def exceptional : Data := ⟨1/4,1/4,1/4,0,0⟩

namespace Cross
open Module
variable (K : Type) [Field K]

def count3 : Sign → Sign → Sign → ℕ
  | .low, .low, .low | .low, .mid, .low => 1
  | _, _, _ => 0

theorem size_t (i j k : Sign) :
    finrank K (C K i ⊓ (A K j ⊓ B K k) : Submodule K (Four K)) = count3 i j k := by
  cases i <;> cases j <;> cases k <;> unfold count3
  case' low.low.low => apply chart (fun u : K => (0,0,0,u)) (fun v => v.2.2.2)
  case' low.mid.low => apply chart (fun u : K => (0,0,0,u)) (fun v => v.2.2.2)
  all_goals first
    | apply vanish; intros a b c d; simp [A,B,C,LinearMap.mem_ker,equations,sub_eq_zero]; grind
    | simp; done
    | rintro ⟨a,b,c,d⟩; simp [A,B,C,LinearMap.mem_ker,equations,sub_eq_zero]; grind

theorem convert2 (i j : Sign) : ((count2 i j:ℤ):ℝ)/finrank K (Four K) = both (1/4) i j := by
  cases i <;> cases j <;> norm_num [count2,both,four]

theorem convert3 (i j k : Sign) :
    ((count3 i j k:ℤ):ℝ)/finrank K (Four K) = exceptional.three i j k := by
  cases i <;> cases j <;> cases k <;> norm_num [count3,exceptional,Data.three,four]

theorem realize {h : ℝ} (hp : 0 < h) : realizes K h 4 exceptional := by
  refine ⟨witness K hp,rfl,four K,fun i => (singles K hp i).1,
    fun i => (singles K hp i).2.1,fun i => (singles K hp i).2.2,?_,?_,?_,?_⟩
  · intro i j
    change share K (sectionAt (A K) h (pt h i) ⊓ sectionAt (B K) h (pt h j)) = _
    rw [section_eq (A K) hp,section_eq (B K) hp,share,size_ab]
    exact convert2 K i j
  · intro i j
    change share K (sectionAt (C K) h (pt h i) ⊓ sectionAt (A K) h (pt h j)) = _
    rw [section_eq (C K) hp,section_eq (A K) hp,share,size_ca]
    exact convert2 K i j
  · intro i j
    change share K (sectionAt (C K) h (pt h i) ⊓ sectionAt (B K) h (pt h j)) = _
    rw [section_eq (C K) hp,section_eq (B K) hp,share,size_cb]
    exact convert2 K i j
  intro i j k
  change share K (sectionAt (C K) h (pt h i) ⊓
    (sectionAt (A K) h (pt h j) ⊓ sectionAt (B K) h (pt h k))) = _
  rw [section_eq (C K) hp,section_eq (A K) hp,section_eq (B K) hp,share,size_t]
  exact convert3 K i j k

end Cross
end FlagResolution.Window
