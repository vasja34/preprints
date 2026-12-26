module

public import SmithLayers.Pass

@[expose] public section

noncomputable section
namespace SmithLayers.Euclid

open SmithLayers.Integral Matrix
variable {E B : Type} [DecidableEq E] [DecidableEq B] [Fintype E] [Fintype B]
  {M N : Matrix E B ℤ} {i : E} {j : B}

/-- Add a row with a nondivisible entry, then divide again. -/
theorem interior {a : E} {b : B}
    (h : M i j ≠ 0) (c : ∀ u, u ≠ i → M u j = 0) (r : ∀ v, v ≠ j → M i v = 0)
    (d : ¬ M i j ∣ M a b) : ∃ N, smaller M N i j := by
  have ne : a ≠ i := by
    rintro rfl
    by_cases t : b = j
    · exact d (t ▸ dvd_refl _)
    exact d (by rw [r b t];exact dvd_zero _)
  have nb : b ≠ j := by
    rintro rfl
    exact d (by rw [c a ne];exact dvd_zero _)
  let g := fun x => if x = i then (1:ℤ) else 0
  let K := shear a g * M
  have k : Reform M K := row_equiv M a _ (by simp [g,ne])
  have u : K i j = M i j := by simp [K,apply_row,g,c a ne]
  have v : K i b = M a b := by simp [K,apply_row,g,r b nb]
  refine ⟨_,k.trans (swept K i j),i,b,?_⟩
  rw [sweep_row K i j b nb,u,v]
  exact ⟨mt Int.dvd_of_tmod_eq_zero d,strict _ _ h⟩

theorem pass (h : M i j ≠ 0) :
    (∃ N, smaller M N i j) ∨ accepted (sweep M i j) i j := by
  by_cases c : ∀ a, a ≠ i → sweep M i j a j = 0
  case neg =>
    push Not at c
    obtain ⟨a,n,d⟩ := c
    exact .inl ⟨_,swept M i j,a,j,d,by rw [sweep_column M i j a n];exact strict _ _ h⟩
  by_cases r : ∀ b, b ≠ j → sweep M i j i b = 0
  case neg =>
    push Not at r
    obtain ⟨b,n,d⟩ := r
    exact .inl ⟨_,swept M i j,i,b,d,by rw [sweep_row M i j b n];exact strict _ _ h⟩
  have w := sweep_at M i j
  have t : sweep M i j i j ≠ 0 := w.trans_ne h
  by_cases v : ∀ a b, sweep M i j i j ∣ sweep M i j a b
  · exact .inr ⟨t,c,r,v⟩
  push Not at v
  obtain ⟨a,b,d⟩ := v
  obtain ⟨N,k,u,z,n,l⟩ := interior t c r d
  rw [w] at l
  exact .inl ⟨N,(swept _ _ _).trans k,u,z,n,l⟩

theorem pivot (h : M i j ≠ 0) : ∃ (N : Matrix E B ℤ) (a : E) (b : B), Reform M N ∧ accepted N a b := by
  induction e : (M i j).natAbs using Nat.strong_induction_on generalizing M i j with
  | ind n ih =>
    rcases pass h with ⟨N,t,a,b,v,w⟩ | u
    · rw [e] at w
      obtain ⟨P,x,y,k,g⟩ := ih _ w v rfl
      exact ⟨P,x,y,t.trans k,g⟩
    exact ⟨_,i,j,swept M i j,u⟩

end SmithLayers.Euclid
