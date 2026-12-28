module

public import PathFactorization.Swap

/-! A supported chain has at most N−1 distinct transitions. A product lift may add zero. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open Finset
open scoped Classical

variable {X Y : Type}

def Captures (P : Chain X) (S : Finset ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b → P a ≠ P b → ∃ t ∈ S, a ≤ t ∧ t < b

variable [Fintype X]

def mergers (P : Chain X) :=
  (univ.filter fun u : X × X => u.1 ≠ u.2).image (times P)

theorem captures {P : Chain X} (h : Stair P) : Captures P (mergers P) := by
  intro a b hab hn
  have he : ¬P b ≤ P a := fun hp => hn (le_antisymm (h.monotone hab) hp)
  change ¬∀ ⦃i j⦄, P b i j → P a i j at he
  push Not at he
  obtain ⟨i,j,hb,ha⟩ := he
  have hij : i ≠ j := by rintro rfl; exact ha ((P a).refl _)
  refine ⟨times P (i,j),mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij⟩,rfl⟩,
    le_of_not_gt fun ht => ha ((timed h i j a).mpr (.inr ht)),?_⟩
  exact ((timed h i j b).mp hb).resolve_left hij

def classes (P : Setoid X) := Fintype.card (Quotient P)

theorem fewer {A B : Setoid X} (h : A ≤ B) {i j : X} (h₁ : ¬ A i j) (h₂ : B i j) :
    classes B < classes A := by
  let f : Quotient A → Quotient B := Quotient.map id (fun _ _ hh => h hh)
  apply Fintype.card_lt_of_surjective_not_injective f
  · intro x
    obtain ⟨y,rfl⟩ := Quotient.mk_surjective x
    exact ⟨Quotient.mk A y,rfl⟩
  · exact fun hf => h₁ (Quotient.exact (hf
      (show f (Quotient.mk A i) = f (Quotient.mk A j) from Quotient.sound h₂)))

theorem merger_count [Nonempty X] {P : Chain X} (h : Stair P) :
    (mergers P).card ≤ Fintype.card X - 1 := by
  let f := fun a => classes (P a)
  have pos (a : ℝ) : 0 < f a := Fintype.card_pos_iff.mpr
    (Nonempty.map (Quotient.mk (P a)) (inferInstance : Nonempty X))
  have hs : ∀ a ∈ mergers P, ∀ b, a < b → f b < f a := by
    intro a ha b hab
    obtain ⟨⟨i,j⟩,hi,rfl⟩ := mem_image.mp ha
    have hij : i ≠ j := (mem_filter.mp hi).2
    apply fewer (h.monotone hab.le) (i:=i) (j:=j)
    · exact fun he => (lt_irrefl _ (((timed h i j _).mp he).resolve_left hij))
    exact (timed h i j b).mpr (.inr hab)
  rw [← card_range (Fintype.card X - 1)]
  refine card_le_card_of_injOn (fun a => f a - 2) ?_ ?_
  · intro a ha
    have hf : f a ≤ Fintype.card X := Fintype.card_quotient_le _
    have hp : 0 < f (a+1) := pos _
    have ht := hs a ha (a+1) (by linarith)
    apply mem_range.mpr
    change f a - 2 < Fintype.card X - 1
    omega
  · intro a ha b hb he
    have h₁ := hs a ha (a+1) (by linarith)
    have h₂ := hs b hb (b+1) (by linarith)
    have hp : 0 < f (a+1) := pos _
    have hq : 0 < f (b+1) := pos _
    change f a - 2 = f b - 2 at he
    rcases lt_trichotomy a b with hlt|he'|hgt
    · have := hs a ha b hlt
      omega
    · exact he'
    · have := hs b hb a hgt
      omega

def budget (P : Chain X) : Finset ℝ := insert 0 (mergers P)

theorem budget_count [Nonempty X] {P : Chain X} (h : Stair P) :
    (budget P).card ≤ Fintype.card X := by
  have he := merger_count h
  have hp := Fintype.card_pos (α := X)
  exact (card_insert_le _ _).trans (by omega)

theorem original_budget {P : Chain X} (h : Stair P) : Captures P (budget P) := by
  intro a b hab hn
  obtain ⟨t,ht,he⟩ := captures h a b hab hn
  exact ⟨t,mem_insert_of_mem ht,he⟩

theorem lifted_budget {P : Chain X} (h : Stair P) :
    Captures (Table.lifted P Y) (budget P) := by
  intro a b hab hn
  by_cases h' : P a = P b
  · refine ⟨0,mem_insert_self ..,?_⟩
    by_contra! hh
    apply hn
    rw [Table.lifted,Table.lifted,h']
    have he : a ≤ 0 ↔ b ≤ 0 := ⟨fun hx => hh hx,fun hx => hab.trans hx⟩
    simp only [he]
  exact original_budget h a b hab h'
end PathFactorization
