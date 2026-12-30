import SplitArithmetic.Generators

/-! Counts include the zero combination. The first excess is measured
above the whole scalar row, including scalars at that very norm. -/
namespace SplitArithmetic

def shell (t n R : ℤ) := {v : Plane | valueAt t n v = R}
def axis (R : ℤ) := {v : Plane | v.2 = 0 ∧ v.1^2 = R}
def offAxis (t n R : ℤ) := {v : Plane | v.2 ≠ 0 ∧ valueAt t n v = R}

variable {t n R : ℤ}

theorem reduced_positive (h : reduced t n) : 0 < 4*n-t^2 := by
  rcases h with ⟨rfl|rfl,a⟩ <;> nlinarith

theorem locate_shell (h : reduced t n) (R : ℤ) :
    shell t n R ⊆ insert (0 : Plane) (↑(candidates ⟨0,-n,1,t⟩ |R|) : Set Plane) := by
  intro v hv
  by_cases g : v = 0
  · exact Or.inl g
  have d : delta ⟨0,-n,1,t⟩ = 4*n-t^2 := by simp [delta,trace,det]
  have q : form ⟨0,-n,1,t⟩ v = valueAt t n v := by simp [area_formula,valueAt]
  refine Or.inr (exhaustive (T := ⟨0,-n,1,t⟩) (by rw [d]; exact reduced_positive h) g ?_)
  change valueAt t n v = R at hv
  rw [fee,q,hv]

theorem shell_finite (h : reduced t n) (R : ℤ) : (shell t n R).Finite :=
  (Set.Finite.insert 0 (Finset.finite_toSet _)).subset (locate_shell h R)

theorem separate_axis (t n R : ℤ) :
    shell t n R = axis R ∪ offAxis t n R := by
  ext v
  by_cases a : v.2 = 0 <;> simp [shell, axis, offAxis, a, valueAt]

theorem subtract_axis (h : reduced t n) (R : ℤ) :
    (shell t n R).ncard = (axis R).ncard + (offAxis t n R).ncard := by
  have e := shell_finite h R
  rw [separate_axis] at e ⊢
  apply Set.ncard_union_eq _ (e.subset Set.subset_union_left) (e.subset Set.subset_union_right)
  exact Set.disjoint_left.mpr fun _ a b => b.1 a.1

theorem axis_zero : (axis 0).ncard = 1 := by
  have h : axis 0 = {(0 : Plane)} := by
    ext ⟨x,y⟩
    simp [axis, Prod.ext_iff, and_comm]
  rw [h,Set.ncard_singleton]

theorem axis_pair {k : ℤ} (h : 0 < k) : (axis (k^2)).ncard = 2 := by
  have e : axis (k^2) = {(k,0),(-k,0)} := by
    ext ⟨x,y⟩
    simp only [axis, Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      sq_eq_sq_iff_eq_or_eq_neg]
    tauto
  rw [e]
  exact Set.ncard_pair (fun a => by have := Prod.mk.inj a; omega)

theorem axis_none (h : ¬∃ k : ℤ, k^2 = R) : (axis R).ncard = 0 := by
  have e : axis R = ∅ := Set.eq_empty_of_forall_notMem fun v a => h ⟨v.1,a.2⟩
  rw [e, Set.ncard_empty]

theorem first_row (h : reduced t n) {x y : ℤ} (g : y ≠ 0) (e : valueAt t n (x,y) ≤ n) :
    (y = 1 ∨ y = -1) ∧ (x = 0 ∨ x = -t*y) ∧ valueAt t n (x,y) = n := by
  have a := clear_norm t n (x,y)
  change 4*valueAt t n (x,y) = (2*x+t*y)^2+(4*n-t^2)*y^2 at a
  have b : y^2 < 4 := by
    by_contra! no
    have l := mul_le_mul_of_nonneg_left no (reduced_positive h).le
    have v := sq_nonneg (2*x+t*y)
    rcases h with ⟨rfl|rfl,p⟩ <;> nlinarith
  have z : y = 1 ∨ y = -1 := by
    have l : -2 < y := by nlinarith
    have u : y < 2 := by nlinarith
    omega
  have u : valueAt t n (x,y) = n := by
    refine le_antisymm e ?_
    simp only [valueAt]
    rcases h with ⟨rfl|rfl,p⟩ <;> rcases z with rfl|rfl <;>
      nlinarith [Int.le_self_sq x,Int.le_self_sq (-x)]
  have k : x*(x+t*y) = 0 := by
    simp only [valueAt] at u
    rcases z with rfl|rfl <;> nlinarith
  exact ⟨z,(mul_eq_zero.mp k).imp_right (fun h => by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left h),u⟩

end SplitArithmetic
