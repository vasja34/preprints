import SplitArithmetic.Reduction

/-! The one-start criterion has no sign restriction. The minimum
algorithm has a sign restriction and handles either orientation. -/
namespace SplitArithmetic

theorem each_start (T : Op) (v : Plane) :
    (∀ x, ∃! A, Generated T A ∧ act A v = x) ↔ |form T v| = 1 := by
  constructor
  · intro h
    have t (x) : ∃ k, act (evaluate T v) k = x := by
      obtain ⟨A,⟨g,e⟩,_⟩ := h x
      obtain ⟨a,b,rfl⟩ := normal_form.mp g
      exact ⟨(a,b),(eval_apply T v _).trans e⟩
    obtain ⟨r,e⟩ := t right
    obtain ⟨s,f⟩ := t up
    have u := act_surfaces (evaluate T v) r s
    rw [e,f,eval_det] at u
    have w : form T v ∣ 1 := ⟨wedge r s, u⟩
    exact (Int.isUnit_iff.mp (isUnit_of_dvd_one w)).elim
      (fun a => by rw [a,abs_one]) (fun a => by rw [a,abs_neg,abs_one])
  intro h x
  obtain ⟨i,g⟩ := (eval_test _ _).mpr h
  obtain ⟨⟨r,s⟩,b⟩ := g x
  refine ⟨mix T r s,⟨normal_form.mpr ⟨_,_,rfl⟩,b⟩,?_⟩
  rintro A ⟨a,c⟩
  obtain ⟨y,z,rfl⟩ := normal_form.mp a
  have p : (y,z) = (r,s) := i (c.trans b.symm)
  cases p
  rfl

namespace Reduction

def orient (T : Op) : Op :=
  if 0 < T.c then T else ⟨-T.a,-T.b,-T.c,-T.d⟩

theorem same_delta (T : Op) : delta (orient T) = delta T := by
  unfold orient
  split
  · rfl
  simp only [delta,det,trace]
  ring

theorem leading {T : Op} (p : 0 < delta T) : (orient T).c = |T.c| ∧ 0 < (orient T).c := by
  have h := (nonzero_corners p).2
  unfold orient
  split
  · next t => exact ⟨(abs_of_pos t).symm,t⟩
  · exact ⟨(abs_of_neg (by omega : T.c < 0)).symm,neg_pos.mpr (by omega)⟩

theorem same_fee {T : Op} (p : 0 < delta T) (x y : ℤ) :
    val (dataOf (orient T)) x y = fee T (x,y) := by
  rw [as_area,fee]
  have a : 0 ≤ form (orient T) (x,y) := by
    by_cases z : (x,y) = 0
    · rw [z,area_formula]
      simp
    exact (pos_area (leading p).2 (by rwa [same_delta]) z).le
  rw [← abs_of_nonneg a]
  unfold orient
  split
  · rfl
  rw [area_formula,area_formula,← abs_neg (T.c * _ + _ - _)]
  congr 1
  ring

theorem both_signs {T : Op} (p : 0 < delta T) :
    let n := descend |T.c|.toNat (dataOf (orient T))
    (∀ x y, x ≠ 0 ∨ y ≠ 0 → n ≤ fee T (x,y)) ∧
    ∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ fee T (x,y) = n := by
  have m := reduction_minimum (leading p).2 (by rwa [same_delta])
  rw [(leading p).1] at m
  unfold least at m
  simpa only [same_fee p] using m

end Reduction
end SplitArithmetic
