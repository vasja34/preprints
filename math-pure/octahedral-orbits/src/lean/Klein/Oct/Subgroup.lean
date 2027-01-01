import Klein.Oct.Roots
/-! Identify the 24 projective lines as a subgroup isomorphic to S₄. -/
namespace Klein.Oct
open V
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

def allI {n : ℕ} (f : Fin n → Bool) := (List.finRange n).all f

theorem all_iff {n : ℕ} {f : Fin n → Bool} :
    allI f = true ↔ ∀ i, f i = true :=
  ⟨fun h i => List.all_eq_true.mp h i (List.mem_finRange i),
    fun h => List.all_eq_true.mpr fun i _ => h i⟩

def pick (a b : V) : F :=
  if a.r ≠ 0 then b.r else if a.i ≠ 0 then b.i else if a.j ≠ 0 then b.j else b.k

def same (a b : V) : Bool := sc (pick b b) a == sc (pick b a) b

theorem pick_nonzero {b : V} (n : b.N ≠ 0) : pick b b ≠ 0 := by
  unfold pick
  split
  · assumption
  split
  · assumption
  split
  · assumption
  · intro h
    simp_all [N,dot]

theorem same_iff {g h : G} {a b : V} (ra : Rep g a) (rb : Rep h b) :
    same a b = true ↔ g = h := by
  rw [same,beq_iff_eq]
  constructor
  · intro e
    have nz := pick_nonzero rb.ne
    have d : pick b a ≠ 0 := by
      intro hi
      have u := (ra.scale nz).ne
      rw [e,N_sc,hi] at u
      simp at u
    exact (show Rep g (sc (pick b a) b) by rw [← e]; exact ra.scale nz).unique (rb.scale d)
  · rintro rfl
    obtain ⟨c,_,rfl⟩ := rb.rescale ra
    have L : pick b (sc c b) = c * pick b b := by unfold pick; split_ifs <;> rfl
    rw [L,sc_mul,mul_comm]

theorem root_norm (i : I) : (root i).N = 4 ∨ (root i).N = 8 := by
  have h : allI (fun j => decide ((root j).N = 4 ∨ (root j).N = 8)) = true := by
    decide +kernel
  exact of_decide_eq_true (all_iff.mp h i)

theorem root_ne (i : I) : (root i).N ≠ 0 := by
  rcases root_norm i with h|h <;> rw [h] <;> decide

def el (i : I) : G := project (root i) (root_ne i)
theorem rep_el (i : I) : Rep (el i) (root i) := rep_project _ _

theorem el_zero : el 0 = 1 := (rep_el 0).unique rep_E

theorem el_inj : Function.Injective el := by
  have t : allI (fun i => allI (fun j =>
      decide (same (root i) (root j) = true → i = j))) = true := by decide +kernel
  intro i j h
  exact of_decide_eq_true (all_iff.mp (all_iff.mp t i) j)
    ((same_iff (rep_el i) (rep_el j)).2 h)

theorem times_ok (i j : I) : el i * el j = el (times i j) := by
  have t : allI (fun i => allI (fun j =>
      same ((root i).prod (root j)) (root (times i j)))) = true := by decide +kernel
  exact (same_iff ((rep_el i).mul (rep_el j)) (rep_el _)).mp (all_iff.mp (all_iff.mp t i) j)

theorem inv_ok (i : I) : (el i)⁻¹ = el (invI i) := by
  have t : allI (fun i => same (root i).cj (root (invI i))) = true := by decide +kernel
  exact (same_iff (rep_el i).inv (rep_el _)).mp (all_iff.mp t i)

def H : Subgroup G where
  carrier := Set.range el
  one_mem' := ⟨0,el_zero⟩
  mul_mem' := by rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩; exact ⟨_,(times_ok i j).symm⟩
  inv_mem' := by rintro _ ⟨i,rfl⟩; exact ⟨_,(inv_ok i).symm⟩

def label (i : I) : H := ⟨el i,i,rfl⟩

theorem label_bij : Function.Bijective label := by
  constructor
  · intro i j h
    exact el_inj (congrArg Subtype.val h)
  · rintro ⟨_,i,rfl⟩
    exact ⟨i,rfl⟩

theorem card_H : Nat.card H = 24 := by
  rw [←Nat.card_congr (Equiv.ofBijective label label_bij),Nat.card_fin]

theorem left_inv (i : I) (x : Fin 4) : perm (invI i) (perm i x) = x := by
  have h : allI (fun j => allI (fun y => decide (perm (invI j) (perm j y) = y))) = true :=
    by decide +kernel
  exact of_decide_eq_true (all_iff.mp (all_iff.mp h i) x)

def P (i : I) : S where
  toFun := perm i
  invFun := perm (invI i)
  left_inv := left_inv i
  right_inv := by
    have hi := left_inv (invI i)
    have h : invI (invI i) = i := el_inj (by rw [← inv_ok,← inv_ok,inv_inv])
    rw [h] at hi
    exact hi

theorem P_bij : Function.Bijective P := by
  rw [Fintype.bijective_iff_injective_and_card,Fintype.card_perm,Fintype.card_fin,Fintype.card_fin]
  refine ⟨?_,rfl⟩
  have h : allI (fun i => allI (fun j => decide
    ((∀ x, perm i x = perm j x) → i = j))) = true := by decide +kernel
  intro i j eq
  exact of_decide_eq_true (all_iff.mp (all_iff.mp h i) j)
    (fun x => congrArg (fun p : S => p x) eq)

theorem P_mul (i j : I) : P (times i j) = P i * P j := by
  have h : allI (fun i => allI (fun j => allI (fun x =>
    decide (perm (times i j) x = perm i (perm j x))))) = true := by decide +kernel
  exact Equiv.Perm.ext fun x =>
    of_decide_eq_true (all_iff.mp (all_iff.mp (all_iff.mp h i) j) x)

noncomputable def octahedral : H ≃* S where
  toEquiv := (Equiv.ofBijective label label_bij).symm.trans (Equiv.ofBijective P P_bij)
  map_mul' := by
    intro a b
    obtain ⟨i,rfl⟩ := label_bij.2 a
    obtain ⟨j,rfl⟩ := label_bij.2 b
    have h : label i * label j = label (times i j) := Subtype.ext (times_ok i j)
    let l := Equiv.ofBijective label label_bij
    change P (l.symm (label i * label j)) = P (l.symm (label i)) * P (l.symm (label j))
    rw [h]
    change P (l.symm (l _)) = P (l.symm (l i)) * P (l.symm (l j))
    simp [P_mul]

end Klein.Oct
