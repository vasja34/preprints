module

public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic

@[expose] public section
noncomputable section

/-! One rational flag. Use the filled coordinate axes first, then keep exactly the strict rank increases in the supplied order. -/

namespace SmithEntropy.Flag

open Module Submodule Function
variable {R : Type} [DecidableEq R] {n : ℕ}
variable (u : R → Prop) (v : Matrix R (Fin n) ℤ)
open scoped Classical

abbrev Label (R : Type) (n : ℕ) := R ⊕ Fin n

def vector : Label R n → R → ℤ :=
  Sum.elim (fun j => Pi.single j 1) (fun i j => v j i)

def rat (R : Type) : (R → ℤ) →ₗ[ℤ] (R → ℚ) where
  toFun x j := x j
  map_add' x y := by ext; simp
  map_smul' k x := by ext; simp

def col (j : Label R n) := rat R (vector v j)

@[simp] theorem axis (j : R) : col v (.inl j) = Pi.single j 1 := by
  ext i
  change (↑((Pi.single j 1 : R → ℤ) i) : ℚ) = _
  by_cases h : i = j <;> simp [h]

def prior (k : ℕ) : Set (Label R n) := {j | Sum.elim u (fun i => i.val < k) j}

def space (k : ℕ) := span ℚ (col v '' prior (n := n) u k)

def active (i : Fin n) : Prop := col v (.inr i) ∉ space u v i.val

def chosen (k : ℕ) : Set (Label R n) :=
  {j | Sum.elim u (fun i => i.val < k ∧ active u v i) j}

def complete : Prop := space u v n = ⊤

omit [DecidableEq R] in
theorem prior_step (i : Fin n) :
    prior (n:=n) u (i.val+1) = insert (.inr i) (prior u i.val) := by
  ext j
  cases j with
  | inl j => simp [prior]
  | inr j => simp [prior, Fin.ext_iff]; omega

theorem chosen_step (i : Fin n) :
    chosen u v (i.val+1) =
      if active u v i then insert (.inr i) (chosen u v i.val) else chosen u v i.val := by
  ext j
  split <;> rename_i h
  all_goals
    cases j with
    | inl j => simp [chosen]
    | inr j =>
      by_cases e : j = i
      · subst j; simp [chosen, h]
      · have t : j.val ≠ i.val := mt Fin.ext e
        simp [chosen, e]; omega

theorem space_step (i : Fin n) :
    space u v (i.val+1) = ℚ ∙ (col v (.inr i)) ⊔ space u v i.val := by
  rw [space, prior_step u i, Set.image_insert_eq, span_insert]; rfl

theorem same_span {k : ℕ} (hk : k ≤ n) :
    span ℚ (col v '' chosen u v k) = space u v k := by
  induction k with
  | zero =>
    have e : chosen u v 0 = prior u 0 := by ext (j|i) <;> simp [chosen,prior]
    rw [e]; rfl
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    have prev := ih (by omega)
    change _ = space u v (i.val+1)
    rw [chosen_step u v i, space_step u v i]
    split
    · rw [Set.image_insert_eq,span_insert,prev]
    · rename_i h
      rw [prev,sup_eq_right.mpr ((span_singleton_le_iff_mem _ _).mpr (not_not.mp h))]

variable [Fintype R]

theorem independent {k : ℕ} (hk : k ≤ n) :
    LinearIndepOn ℚ (col v) (chosen u v k) := by
  induction k with
  | zero =>
    have ex (j : chosen u v 0) : ∃ r : R, j.val = .inl r := by
      rcases j with ⟨j|i,h⟩
      · exact ⟨j,rfl⟩
      · simp [chosen] at h
    choose f e using ex
    have inj : Injective f := fun a b h => Subtype.ext ((e a).trans
      ((congrArg Sum.inl h).trans (e b).symm))
    have eq : (fun j : chosen u v 0 => col v j.val) = (Pi.basisFun ℚ R) ∘ f := by
      ext1 j
      rw [e j,axis,comp_apply,Pi.basisFun_apply]
    unfold LinearIndepOn
    rw [eq]
    exact (Pi.basisFun ℚ R).linearIndependent.comp _ inj
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    have prev := ih (by omega)
    rw [chosen_step u v i]
    split
    · rename_i h
      apply prev.insert
      rw [same_span u v (Nat.le_of_lt i.isLt)]
      exact h
    · exact prev

theorem rank_chosen {k : ℕ} (hk : k ≤ n) :
    finrank ℚ (space u v k) = (chosen u v k).toFinset.card := by
  have h := independent u v hk
  have e : Set.range (fun j : chosen u v k => col v j.val) = col v '' chosen u v k :=
    Set.range_domRestrict (col v) (chosen u v _)
  rw [← same_span u v hk, ← e, finrank_span_eq_card h, Set.toFinset_card]

theorem gain (i : Fin n) :
    finrank ℚ (space u v (i.val+1)) =
      finrank ℚ (space u v i.val) + if active u v i then 1 else 0 := by
  rw [rank_chosen _ _ i.isLt,rank_chosen _ _ i.isLt.le,chosen_step]
  split
  · rw [Set.toFinset_insert,Finset.card_insert_of_notMem]
    rw [Set.mem_toFinset]; simp [chosen]
  · simp

theorem chosen_range (h : complete u v) :
    ∃ f : R → Label R n, Injective f ∧ Set.range f = chosen u v n := by
  have li := independent u v le_rfl
  have e : Set.range (fun j : chosen u v n => col v j.val) = col v '' chosen u v n :=
    Set.range_domRestrict (col v) (chosen u v _)
  let b := Basis.mk li (by rw [e, same_span u v le_rfl]; exact h.ge)
  let a := (Pi.basisFun ℚ R).indexEquiv b
  exact ⟨Subtype.val ∘ a,Subtype.val_injective.comp a.injective,
    by rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ,Subtype.range_val]⟩

omit [Fintype R] in
theorem full_of_more {w : R → Prop} (hw : ∀ j, u j → w j) (h : complete u v) :
    complete w v := by
  apply top_unique
  refine le_trans h.ge (span_mono (Set.image_mono ?_))
  rintro (j|i) hj
  · exact hw j hj
  · exact hj

omit [Fintype R] in
theorem lift_active {w : R → Prop} (hw : ∀ j, u j → w j) (i : Fin n)
    (hi : active w v i) : active u v i := by
  intro hx
  apply hi
  refine span_mono (Set.image_mono ?_) hx
  rintro (j|j) hj
  · exact hw j hj
  · exact hj

end SmithEntropy.Flag
