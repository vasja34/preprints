import Klein.Family.Lines
import Klein.Oct.Subgroup

/-! Only the abstract permutation labels are shared with the single-prime proof. -/
namespace Klein.Family
open Q
export Oct (I S P times invI allI all_iff P_mul P_bij)

def root : I → Q ℤ :=
  ![⟨2,0,0,0⟩,
    ⟨0,2,0,0⟩,
    ⟨0,0,2,0⟩,
    ⟨0,0,0,2⟩,
    ⟨0,0,2,-2⟩,
    ⟨0,0,2,2⟩,
    ⟨0,2,-2,0⟩,
    ⟨0,2,0,-2⟩,
    ⟨0,2,0,2⟩,
    ⟨0,2,2,0⟩,
    ⟨1,-1,-1,-1⟩,
    ⟨1,-1,-1,1⟩,
    ⟨2,-2,0,0⟩,
    ⟨1,-1,1,-1⟩,
    ⟨1,-1,1,1⟩,
    ⟨2,0,-2,0⟩,
    ⟨2,0,0,-2⟩,
    ⟨2,0,0,2⟩,
    ⟨2,0,2,0⟩,
    ⟨1,1,-1,-1⟩,
    ⟨1,1,-1,1⟩,
    ⟨2,2,0,0⟩,
    ⟨1,1,1,-1⟩,
    ⟨1,1,1,1⟩]


def rootPair (i j : I) : Prop :=
  i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧ times i i ≠ j ∧ times j j ≠ i ∧ times i j ≠ 0

instance (i j : I) : Decidable (rootPair i j) := by unfold rootPair; infer_instance

set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

theorem root_norm (i : I) : (root i).N = 4 ∨ (root i).N = 8 := by
  have h : allI (fun j => decide ((root j).N = 4 ∨ (root j).N = 8)) = true := by
    decide +kernel
  exact of_decide_eq_true (all_iff.mp h i)

variable {p : ℕ} [Fact p.Prime] [Large p]
noncomputable section

theorem root_ne (i : I) : (red p (root i)).N ≠ 0 := by
  rw [red_N]
  rcases root_norm i with h|h
  · rw [h]
    simpa using (four (p:=p))
  · rw [h]
    simpa using (eight (p:=p))

def el (p : ℕ) [Fact p.Prime] [Large p] (i : I) : G p := project _ (root_ne i)
theorem rep_el (i : I) : Rep (el p i) (red p (root i)) := rep_project _ _

theorem el_zero : el p 0 = 1 := by
  have e := rep_el (p:=p) 0
  rw [show root 0 = E by decide,red_E] at e
  exact e.unique rep_E

theorem el_inj : Function.Injective (el p) := by
  have t : allI (fun i => allI (fun j =>
      decide (i ≠ j → apart (root i) (root j) = true))) = true := by decide +kernel
  intro i j h
  by_contra bad
  exact different (rep_el i) (rep_el j)
    (of_decide_eq_true (all_iff.mp (all_iff.mp t i) j) bad) h

theorem times_ok (i j : I) : el p i * el p j = el p (times i j) := by
  have t : allI (fun i => allI (fun j =>
      matchLine ((root i).prod (root j)) (root (times i j)))) = true := by decide +kernel
  have m := (rep_el (p:=p) i).mul (rep_el j)
  rw [red_prod] at m
  exact matched m (rep_el _) (all_iff.mp (all_iff.mp t i) j)

theorem inv_ok (i : I) : (el p i)⁻¹ = el p (invI i) := by
  have t : allI (fun i => matchLine (root i).cj (root (invI i))) = true := by decide +kernel
  have m := (rep_el (p:=p) i).inv
  rw [red_cj] at m
  exact matched m (rep_el _) (all_iff.mp t i)

def H (p : ℕ) [Fact p.Prime] [Large p] : Subgroup (G p) where
  carrier := Set.range (el p)
  one_mem' := ⟨0,el_zero⟩
  mul_mem' := by rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩; exact ⟨_,(times_ok i j).symm⟩
  inv_mem' := by rintro _ ⟨i,rfl⟩; exact ⟨_,(inv_ok i).symm⟩

def label (p : ℕ) [Fact p.Prime] [Large p] (i : I) : H p := ⟨el p i,i,rfl⟩

theorem label_bij : Function.Bijective (label p) := by
  constructor
  · intro i j h
    exact el_inj (congrArg Subtype.val h)
  · rintro ⟨_,i,rfl⟩
    exact ⟨i,rfl⟩

theorem card_H : Nat.card (H p) = 24 := by
  rw [←Nat.card_congr (Equiv.ofBijective (label p) label_bij),Nat.card_fin]

def octahedral (p : ℕ) [Fact p.Prime] [Large p] : H p ≃* S where
  toEquiv := (Equiv.ofBijective (label p) label_bij).symm.trans (Equiv.ofBijective P P_bij)
  map_mul' := by
    intro a b
    obtain ⟨i,rfl⟩ := label_bij.2 a
    obtain ⟨j,rfl⟩ := label_bij.2 b
    have h : label p i * label p j = label p (times i j) := Subtype.ext (times_ok i j)
    let l := Equiv.ofBijective (label p) label_bij
    change P (l.symm (label p i * label p j)) = P (l.symm (label p i)) * P (l.symm (label p j))
    rw [h]
    change P (l.symm (l _)) = P (l.symm (l i)) * P (l.symm (l j))
    simp [P_mul]

abbrev X (p : ℕ) [Fact p.Prime] [Large p] := G p ⧸ H p

def away (v : Q ℤ) : Bool := allI fun i => apart v (root i)

theorem outside {g : G p} {v : Q ℤ} (r : Rep g (red p v))
    (e : away v = true) : g ∉ H p := by
  rintro ⟨i,rfl⟩
  exact (different r (rep_el i) (all_iff.mp e i)) rfl
end
end Klein.Family
