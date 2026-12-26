module

public import SmithLayers.InteriorBlock

@[expose] public section

noncomputable section
namespace SmithLayers.Euclid

open SmithLayers.Integral Matrix
variable {E B : Type} [DecidableEq E] [DecidableEq B] [Fintype E] [Fintype B]
  {M N : Matrix E B ℤ} {i : E} {j : B}

omit [DecidableEq E] in
theorem all_entries {d : ℤ} {q : B → ℤ} (r : Reform M (Matrix.diagonal q))
    (h : ∀ a b, d ∣ M a b) (x : B) : d ∣ q x := by
  have t : DividesAll M 1 d := by
    intro u v
    rw [Matrix.det_fin_one]
    exact h _ _
  have z := r.divides t (fun _ => x) (fun _ => x)
  simpa only [Matrix.det_fin_one,submatrix_apply,Matrix.diagonal_apply_eq] using z

theorem continue_smith (h : accepted M i j) {q : Rest j → ℤ}
    (k : Smith (lower M i j) q) :
    ∃ t : B → ℤ, Smith M t := by
  let w : Unit ⊕ Rest j → ℤ := Sum.elim (fun _ => M i j) q
  have u : Reform M (Matrix.diagonal w) := (separate h).trans (attach_one _ k.1.reform)
  have v (b : Rest j) : M i j ∣ q b := all_entries k.1.reform
    (fun a b => h.2.2.2 a.val b.val) b
  have o (a b) : w a ∣ w b ∨ w b ∣ w a := by
    rcases a with _|a <;> rcases b with _|b
    · exact .inl (dvd_refl _)
    · exact .inl (v b)
    · exact .inr (v a)
    · exact k.2.2 _ _
  let f := (splitAt j).symm
  let z := w ∘ f
  refine ⟨fun b => (z b).natAbs,
    ((u.trans (rename_diag w f)).trans (abs_diag z)).rectangular,fun _ => Int.natCast_nonneg _,?_⟩
  intro a b
  simp only [Int.natCast_natAbs,abs_dvd,dvd_abs,z,Function.comp_apply]
  exact o _ _

omit [DecidableEq E] in
theorem done (h : ∀ a b, M a b = 0) : Smith M (fun _ : B => 0) := by
  have u : Reform M (Matrix.diagonal fun _ : B => (0:ℤ)) := by
    apply Reform.test
    intro G _ x
    simp [funext_iff,act,h]
  exact ⟨u.rectangular,fun _ => le_rfl,fun _ _ => .inl (dvd_refl _)⟩

/-- The Euclidean implementation uses the pivot size for restarts and
the number of remaining columns for accepted pivots. -/
theorem elimination (M : Matrix E B ℤ) : ∃ t : B → ℤ, Smith M t := by
  induction e : Fintype.card B using Nat.strong_induction_on generalizing E B with
  | ind n ih =>
    by_cases z : ∀ a b, M a b = 0
    · exact ⟨_,done z⟩
    push Not at z
    obtain ⟨a,b,nz⟩ := z
    obtain ⟨N,i,j,r,h⟩ := pivot nz
    have u : Fintype.card (Rest j) < n := by
      rw [← e]
      exact Fintype.card_subtype_lt (x:=j) (fun v => v rfl)
    obtain ⟨q,l⟩ := ih _ u (lower N i j) rfl
    obtain ⟨t,s⟩ := continue_smith h l
    exact ⟨t,(r.trans s.1.reform).rectangular,s.2⟩

end SmithLayers.Euclid
