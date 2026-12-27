module

public import SmithEntropy.Limits

@[expose] public section
noncomputable section

/-! Read the visible mass before subtracting from the full length. Each finite approximant comes from one common pair. -/

namespace SmithEntropy.Escape

open Finset Real Layers
variable {a b N r B : ℕ} {x : Profile}
open Filter Topology
variable {c : Query → ℝ} {L : Prime → ℝ} {X : ℕ → Profile}

theorem Record.pair (ha : 0 < a) (hb : 0 < b) (t : Record a b c L X) (m : ℕ) :
    let I := Fin (a*(m+1))
    let J := Fin (b*(m+1))
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (g : Gluing I J G),
      g.Passes ∧ layer G = X m ∧ Nat.card G = order (bound a b m) (X m) := by
  let I := Fin (a*(m+1))
  let J := Fin (b*(m+1))
  have ip : 0 < a*(m+1) := by positivity
  have jp : 0 < b*(m+1) := by positivity
  let : Nonempty I := ⟨⟨0,ip⟩⟩
  let : Nonempty J := ⟨⟨0,jp⟩⟩
  have h : Valid (limit I J) (width I J) (X m) := by
    simpa [limit,width,I,J,room,bound] using t.valid m
  obtain ⟨G,_,_,g,ok,le⟩ := (attainable I J _).mpr h
  refine ⟨G,inferInstance,inferInstance,g,ok,le,?_⟩
  have o := (actual g ok).2
  rw [le] at o
  simpa [limit,I,J,bound] using o.symm

def mass (c : Query → ℝ) (p : Prime) := ⨆ k : ℕ, ∑ i ∈ range k, c (p,i)
def hidden (c : Query → ℝ) (L : Prime → ℝ) (p : Prime) := L p - mass c p

theorem visible_bounds (h : Region a b c L) (p : Prime) :
    0 ≤ mass c p ∧ mass c p ≤ L p := by
  have e : BddAbove (Set.range (fun k : ℕ => ∑ i ∈ range k, c (p,i))) :=
    ⟨L p, by rintro _ ⟨i,rfl⟩; exact h.partialSum p i⟩
  exact ⟨by simpa [mass] using le_ciSup e 0,ciSup_le (h.partialSum p)⟩

theorem loss_only (ha : 0 < a) (hb : 0 < b) (d : Prime → ℝ) :
    (∃ c L X, Record a b c L X ∧ hidden c L = d) ↔
      (∀ p, 0 ≤ d p) ∧ ∀ s : Finset Prime, ∑ p ∈ s, d p * log p.val ≤
        2 * binEntropy (theta a b) := by
  constructor
  · rintro ⟨c,L,X,t,rfl⟩
    have h := necessary ha hb t
    refine ⟨fun p => sub_nonneg.mpr (visible_bounds h p).2, fun s => ?_⟩
    apply le_trans _ (h.budget s)
    exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
      (sub_le_self _ (visible_bounds h p).1) (log_prime p).le
  · rintro ⟨pos,e⟩
    have h : Region a b 0 d :=
      ⟨by simp,fun _ => by simp [rho];positivity,fun _ _ _ _ => le_rfl,
        by simpa using pos,e⟩
    exact ⟨0,d,_,sufficient ha hb h,by ext1;simp [hidden,mass]⟩

def two : Prime := ⟨2,Nat.prime_two⟩

theorem ceiling (h : Region a b c L) : hidden c L two ≤ 2 := by
  obtain ⟨z,_⟩ := visible_bounds h two
  apply le_trans (sub_le_self _ z)
  apply le_of_mul_le_mul_right _ (log_prime two)
  have v := (h.budget {two}).trans (mul_le_mul_of_nonneg_left binEntropy_le_log_two
    (by norm_num))
  simpa [two] using v

def extreme (p : Prime) : ℝ := if p = two then 2 else 0

theorem boundary : Region 1 1 0 extreme := by
  refine ⟨by simp,fun q => by norm_num [rho],fun _ _ _ _ => le_rfl,
    fun p k => by simp [extreme];split <;> norm_num,?_⟩
  intro s
  have e : theta 1 1 = 2⁻¹ := by norm_num [theta]
  rw [binEntropy_eq_log_two.mpr e]
  have clear (p : Prime) : extreme p * log p.val = if p = two then 2 * log p.val else 0 := by
    by_cases h : p = two <;> simp [extreme,h]
  simp_rw [clear]
  rw [sum_ite_eq']
  by_cases h : two ∈ s
  · rw [ite_eq_left h];simp [two]
  · rw [ite_eq_right h]; exact mul_nonneg (by norm_num) (log_nonneg (by norm_num))

theorem sharp : ∃ X, Record 1 1 0 extreme X ∧ hidden 0 extreme two = 2 :=
  ⟨_,sufficient (by decide) (by decide) boundary,by simp [hidden,extreme,mass]⟩

end SmithEntropy.Escape
