import SplitArithmetic.Stationary

/-! Use the left slots for stationary values and the right slots for
independent relations. All target equations share one offset U. -/
namespace SplitArithmetic.Build
open Module
variable {ρ κ G : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] [DecidableEq κ]
  {h : ℕ} [AddCommGroup G]

abbrev Scheme (ρ κ : Type) (h : ℕ) := Plan (ρ ⊕ κ) (Option ρ) h

def dest : Option (ρ ⊕ κ) → Option ρ
  | some (.inl i) => some i
  | some (.inr _) => none
  | none => none

def shift (W : ρ → Col (ρ ⊕ κ)) (V : Col κ →ₗ[ℤ] Col (ρ ⊕ κ)) :
    Option (ρ ⊕ κ) → Col (ρ ⊕ κ)
  | none => 0
  | some (.inl i) => -W i
  | some (.inr j) => V (piece j)

def installs (P : Scheme ρ κ h) (W : ρ → Col (ρ ⊕ κ)) (V : Col κ →ₗ[ℤ] Col (ρ ⊕ κ))
    (U : Col (ρ ⊕ κ)) :=
  P.target = dest ∧ ∀ j, P.total j = U + shift W V j

theorem design (p : 0 < h) (g : h < Fintype.card (ρ ⊕ κ)) (W : ρ → Col (ρ ⊕ κ))
    (V : Col κ →ₗ[ℤ] Col (ρ ⊕ κ)) (s : ∀ j, (h:ℤ) ∣ size (shift W V j)) :
    ∃ P : Scheme ρ κ h, ∃ U, installs P W V U := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (p.trans g)
  have k (j : Option (ρ ⊕ κ)) :
      ∃ v : Finset (ρ ⊕ κ), v.card = h-1 ∧ j.getD a ∉ v := by
    obtain ⟨v,t,u,_⟩ := avoid_two p g (j.getD a) a
    exact ⟨v,t,u⟩
  choose H c d using k
  obtain ⟨U,w,e,t⟩ := pad p g _ H c s
  have l : Function.Surjective (dest : Option (ρ ⊕ κ) → Option ρ) := by
    rintro (_|x)
    · exact ⟨none,rfl⟩
    exact ⟨some (.inl x),rfl⟩
  let P : Scheme ρ κ h :=
    ⟨H,w,dest,e,fun j => by rw [c];omega,fun i => d (some i),l⟩
  exact ⟨P,U,rfl,t⟩

theorem positions {q : Col (ρ ⊕ κ) →ₗ[ℤ] G} (e : Function.Surjective q)
    {V : Col κ →ₗ[ℤ] Col (ρ ⊕ κ)} (k : V.range = q.ker)
    {w : Col ρ →ₗ[ℤ] G} {χ : G →ₗ[ℤ] ZMod h} (a : χ ∘ₗ q = lengthMap _ h)
    (d : w.range ≤ χ.ker) :
    ∃ W : ρ → Col (ρ ⊕ κ), (∀ i, q (W i) = w (piece i)) ∧
      ∀ j, (h:ℤ) ∣ size (shift W V j) := by
  choose W b using (fun i => e (w (piece i)))
  refine ⟨W,b,fun j => ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← length_at, ← a,LinearMap.comp_apply]
  rcases j with _|(i|i)
  · simp [shift]
  · rw [shift,map_neg,b,map_neg,neg_eq_zero]
    exact d (LinearMap.mem_range_self _ _)
  have l : V (piece i) ∈ V.range := LinearMap.mem_range_self _ _
  rw [k,LinearMap.mem_ker] at l
  rw [shift,l,map_zero]

end SplitArithmetic.Build
