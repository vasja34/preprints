module

public import FourChannels.Carry
public import Mathlib.GroupTheory.GroupAction.Jordan

@[expose] public section
noncomputable section

/-! A subgroup covering the coincidences of four words is sufficient.
In particular we never require the generated group to contain an odd element. -/

namespace FourChannels
open Equiv Perm MulAction

theorem covers_of_alternating {W : Type} [Fintype W] [DecidableEq W]
    {H : Subgroup (Perm W)} (n : 6 ≤ Fintype.card W)
    (h : alternatingGroup W ≤ H) : Covers H := by
  intro x y hs
  obtain ⟨p,rfl⟩ := hs.extend
  rcases Int.units_eq_one_or (sign p) with hp | hp
  · exact ⟨p,h (mem_alternatingGroup.mpr hp),rfl⟩
  let F : Finset W := {x.a,x.b,x.i,x.j}
  have hF : F.card ≤ 4 := by
    unfold F
    have h₁ := Finset.card_insert_le x.a {x.b,x.i,x.j}
    have h₂ := Finset.card_insert_le x.b {x.i,x.j}
    have h₃ := Finset.card_insert_le x.i {x.j}
    have h₄ := Finset.card_singleton x.j
    omega
  have hl : 1 < Fᶜ.card := by rw [Finset.card_compl]; omega
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hl
  refine ⟨p * swap u v,h (mem_alternatingGroup.mpr ?_),?_⟩
  · simp [hp, sign_swap huv]
  · simp [F] at hu hv
    simp only [Quad.map, Perm.mul_apply, swap_apply_def]
    grind

variable {d : ℕ} [NeZero d] {H : Subgroup (Perm (Grid d))}

omit [NeZero d] in
theorem block_move {B : Set (Grid d)} (h : IsBlock H B)
    {p : Perm (Grid d)} (hp : p ∈ H) {u v : Grid d}
    (hu : u ∈ B) (hv : v ∈ B) (he : p v = v) : p u ∈ B := by
  let g : H := ⟨p,hp⟩
  have he' : g • v = v := he
  have eq := h.smul_eq_of_mem (g := g) hv (he'.symm ▸ hv)
  change g • u ∈ B
  exact eq ▸ Set.smul_mem_smul_set (a := g) hu

theorem primitive_lines [Nontrivial (Fin d)]
    (hr : ∀ b t, row b t ∈ H) (hc : ∀ a t, column a t ∈ H) :
    IsPreprimitive H (Grid d) where
  exists_smul_eq := by
    rintro ⟨a,b⟩ ⟨x,y⟩
    refine ⟨⟨column x (y-b) * row b (x-a),H.mul_mem (hc _ _) (hr _ _)⟩,?_⟩
    change (column x (y-b) * row b (x-a)) (a,b) = _
    simp
  isTrivialBlock_of_isBlock := by
    intro B h
    change B.Subsingleton ∨ B = Set.univ
    by_cases hB : B.Subsingleton
    · exact Or.inl hB
    right
    obtain ⟨⟨a,b⟩,hab,⟨i,j⟩,hij,ne⟩ := Set.not_subsingleton_iff.mp hB
    have horizontal (x y z w : Fin d) (hxy : (x,y) ∈ B) (hzw : (z,w) ∈ B) (hyw : w ≠ y)
        (q : Fin d) : (q,y) ∈ B := by
      simpa using block_move h (hr y (q-x)) hxy hzw (by simp [hyw])
    have vertical (x y z w : Fin d) (hxy : (x,y) ∈ B) (hzw : (z,w) ∈ B) (hxz : z ≠ x)
        (q : Fin d) : (x,q) ∈ B := by
      simpa using block_move h (hc x (q-y)) hxy hzw (by simp [hxz])
    apply Set.eq_univ_of_forall
    rintro ⟨x,y⟩
    by_cases he : j = b
    · have hn : i ≠ a := by grind
      obtain ⟨q,hq⟩ := exists_ne y
      have f := vertical _ _ _ _ hab hij hn
      exact horizontal _ _ _ _ (f y) (f q) hq x
    · obtain ⟨q,hq⟩ := exists_ne x
      have f := horizontal _ _ _ _ hab hij he
      exact vertical _ _ _ _ (f x) (f q) hq y

theorem three_corners (h₀ : (1 : Fin d) ≠ 0) :
    row 0 1 * column 0 1 * row 0 (-1) * column 0 (-1) =
      (swap (0,0) (0,1) * swap (0,0) (1,0) : Perm (Grid d)) := by
  ext ⟨x,y⟩ : 1
  have hn : (-1 : Fin d) ≠ 0 := neg_ne_zero.mpr h₀
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 1
    · subst y
      simp [swap_apply_def, h₀, Ne.symm h₀, hn]
    · by_cases hy' : y = 0
      · subst y
        simp [swap_apply_def, h₀, hn, Ne.symm h₀]
      · simp [swap_apply_def, Ne.symm h₀, hy, hy', ← sub_eq_add_neg, sub_eq_zero]
  · by_cases hy : y = 0
    · subst y
      by_cases he : x = 1
      · subst x
        simp [h₀]
      · simp [swap_apply_def, hx, he, ← sub_eq_add_neg, sub_eq_zero]
    · simp [swap_apply_def, hx, hy]

open scoped Fin.CommRing in
theorem grid_covers (hd : 3 ≤ d) (hs : gridShift d ∈ H) (hw : exchange d ∈ H) :
    Covers H := by
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have h₀ : (1 : Fin d) ≠ 0 := one_ne_zero
  obtain ⟨hr,hc⟩ := lines hs hw
  have mem := H.mul_mem (H.mul_mem (H.mul_mem (hr 0 1) (hc 0 1)) (hr 0 (-1))) (hc 0 (-1))
  rw [three_corners h₀] at mem
  apply covers_of_alternating
  · simp [Grid]
    nlinarith
  apply alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem
    (primitive_lines hr hc) _ mem
  exact isThreeCycle_swap_mul_swap_same (by simp [Ne.symm h₀]) (by simp [Ne.symm h₀])
    (by simp [Ne.symm h₀])

omit [NeZero d] in
theorem square_exchange (T : Table (Fin d)) : Covariant (square T) (exchange d) := by
  intro x
  exact mul_comm _ _

end FourChannels
