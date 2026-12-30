import Observations.Rivals

/-! Written names can all be made silent by one simultaneous shift.
All comparisons of the selected output positions are preserved. -/
namespace Observations.Trials
open Signed Handle

def addressList : List Handle := [lp,lm,mp,mm,rp,rm]

def moveAll (s : Device) (n : Int) : Device :=
  ⟨s.coeff,s.left ◇ nameOf n,s.mid ◇ nameOf n,s.right ◇ nameOf n⟩

def radius : List Int → Nat
  | [] => 0
  | x :: xs => max x.natAbs (radius xs)

theorem inside {x : Int} {xs : List Int} (g : x ∈ xs) : x.natAbs ≤ radius xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [radius]
    rcases List.mem_cons.mp g with e|h
    · rw [e]; omega
    have := ih h
    omega

theorem address_bound (s : Device) (g : Handle) :
    (loc s g).natAbs ≤ radius (addressList.map (loc s)) :=
  inside (List.mem_map.mpr ⟨g,by cases g <;> simp [addressList],rfl⟩)

variable {s : Device}

theorem moved_location (s : Device) (n : Int) (g : Handle) :
    loc (moveAll s n) g = loc s g + n := by
  cases g <;> simp only [loc,moveAll,uu,dd,vv,ww,weight,nameOf,weight_onto] <;> omega

theorem moved_legal (h : Legal s) (n : Int) : Legal (moveAll s n) := by
  simp only [sign_rules,moveAll,uu,dd,vv,ww,weight,nameOf,weight_onto] at *
  omega

theorem moved_law (h : Legal s) (n : Int) : Law (moveAll s n) ↔ Law s := by
  rw [law_iff (moved_legal h n),law_iff h]
  simp only [Aligned,moveAll,uu,dd,vv,ww,weight,nameOf,weight_onto]
  omega

theorem moved_handle (h : Legal s) (n : Int) : query (moveAll s n) = query s := by
  funext i
  rw [incidence (moved_legal h n),incidence h]
  have e (x y : Int) : x+n = y+n ↔ x = y := by omega
  simp only [hits,moved_location,meets,e]

theorem silent (h : Legal s) (N : List Term) (n : Int)
    (lo : (radius (N.map weight) : Int) + radius (addressList.map (loc s)) < n)
    (x : Term) (p : x ∈ N) : written (moveAll s n) x = quiet := by
  have b := inside (List.mem_map.mpr ⟨x,p,rfl⟩ : weight x ∈ N.map weight)
  have e (i : Handle) : meets (weight x) (loc (moveAll s n) i) = false := by
    have := address_bound s i
    rw [meets_no,moved_location]
    omega
  simp only [table (moved_legal h n),hits,e,quiet,Bool.false_or]

theorem hidden {H : List Handle} (p : ¬Enough H) (N : List Term) :
    ∃ s t, Legal s ∧ Legal t ∧ Law s ∧ ¬Law t ∧ H.map (query s) = H.map (query t) ∧
      (∀ i ∈ N, written s i = quiet ∧ written t i = quiet) := by
  obtain ⟨s,t,h,g,y,x,k⟩ := rivals_exist p
  let n := (radius (N.map weight) : Int) + radius (addressList.map (loc s)) +
    radius (addressList.map (loc t)) + 1
  refine ⟨moveAll s n,moveAll t n,moved_legal h n,moved_legal g n,(moved_law h n).mpr y,
    fun e => x ((moved_law g n).mp e),?_,?_⟩
  · rw [moved_handle h,moved_handle g]
    exact fixed_match.mpr k
  intro i f
  exact ⟨silent h N n (by unfold n; omega) i f,silent g N n (by unfold n; omega) i f⟩

end Observations.Trials
