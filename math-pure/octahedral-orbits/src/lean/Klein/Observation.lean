import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets

/-!
One witness answers a finite list of requests. A new witness may be used
on each set of positions. The local condition is on exactly k positions.
-/
namespace Klein
universe u v w
variable {W : Type u} {P : Type v} {I : Type w}

def Realizes (r : W → P → Prop) (p : I → P) (s : Finset I) : Prop :=
  ∃ g : W, ∀ i ∈ s, r g (p i)

def Local (r : W → P → Prop) (k : ℕ) (p : I → P) : Prop :=
  ∀ s : Finset I, s.card = k → Realizes r p s

def Sufficient (r : W → P → Prop) (k : ℕ) : Prop :=
  ∀ (n : ℕ), k ≤ n → ∀ p : Fin n → P, Local r k p → ∃ g : W, ∀ i, r g (p i)

/-- A demand is accepted by all but at most one of the given witnesses. -/
def Popular {k : ℕ} (r : W → P → Prop) (w : Fin (k+1) → W) (p : P) : Prop :=
  ∃ i, ∀ j, j ≠ i → r (w j) p

def Interpolates (r : W → P → Prop) (k : ℕ) : Prop :=
  ∀ w : Fin (k+1) → W, ∃ g, ∀ p, Popular r w p → r g p

variable {r : W → P → Prop} {k : ℕ} {p : I → P}

theorem Local.smaller [Fintype I] (h : Local r k p) (hi : k ≤ Fintype.card I)
    (s : Finset I) (hs : s.card ≤ k) : Realizes r p s := by
  obtain ⟨t, sub, ht⟩ := Finset.exists_superset_card_eq hs hi
  obtain ⟨g, good⟩ := h t ht
  exact ⟨g, fun i hmem => good i (sub hmem)⟩

theorem Sufficient.mono {l : ℕ} (h : Sufficient r k) (hl : k ≤ l) : Sufficient r l := by
  intro n hn p hp
  exact h n (le_trans hl hn) p fun s hs =>
    hp.smaller (by simpa using hn) s (le_of_eq_of_le hs hl)

/-- The witness-combination rule is enough even for an infinite request alphabet. -/
theorem Interpolates.sufficient (merge : Interpolates r k) : Sufficient r k := by
  classical
  intro n hn p loc
  suffices all : ∀ s : Finset (Fin n), Realizes r p s by
    obtain ⟨g, good⟩ := all Finset.univ
    exact ⟨g, fun i => good i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases small : s.card ≤ k
    · exact loc.smaller (by simpa using hn) s small
    have enough : Fintype.card (Fin (k+1)) ≤ Fintype.card ↥s := by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact Nat.lt_of_not_ge small
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le enough
    have sub : ∀ i, Realizes r p (s.erase (e i).val) :=
      fun i => ih _ (Finset.erase_ssubset (e i).property)
    unfold Realizes at sub
    choose w hw using sub
    obtain ⟨g, good⟩ := merge w
    refine ⟨g, fun a ha => good _ ?_⟩
    by_cases hit : ∃ i, a = (e i).val
    · obtain ⟨i, rfl⟩ := hit
      exact ⟨i, fun j hji => hw j _ (Finset.mem_erase.mpr
        ⟨fun h => hji (e.injective (Subtype.ext h.symm)), ha⟩)⟩
    · exact ⟨0, fun j _ => hw j _ (Finset.mem_erase.mpr ⟨fun h => hit ⟨j,h⟩,ha⟩)⟩

theorem small_popular {w : Fin (k+1) → W} (s : Finset I) (hs : s.card ≤ k)
    (h : ∀ i, Popular r w (p i)) : Realizes r p s := by
  classical
  unfold Popular at h
  choose skip hskip using h
  have lt : (s.image skip).card < (Finset.univ : Finset (Fin (k+1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le (le_trans Finset.card_image_le hs)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  exact ⟨w j, fun i hi => hskip i j (fun e => hj (Finset.mem_image.mpr ⟨i,hi,e.symm⟩))⟩

theorem Sufficient.interpolate [Finite P] (h : Sufficient r k) : Interpolates r k := by
  classical
  intro w
  let J := {p : P // Popular r w p}
  let _ := Fintype.ofFinite J
  let n := Fintype.card J
  let e : Fin n ≃ J := (Fintype.equivFin J).symm
  let q : Fin n → P := fun i => (e i).val
  have small : ∀ s : Finset (Fin n), s.card ≤ k → Realizes r q s :=
    fun s hs => small_popular s hs (fun i => (e i).property)
  have all : ∃ g, ∀ i, r g (q i) := by
    by_cases le : k ≤ n
    · exact h n le q (fun s hs => small s hs.le)
    · obtain ⟨g,hg⟩ := small Finset.univ (by simpa using le_of_not_ge le)
      exact ⟨g, fun i => hg i (Finset.mem_univ i)⟩
  obtain ⟨g, hg⟩ := all
  refine ⟨g,fun y hy => ?_⟩
  obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
  have eq : q i = y := congrArg Subtype.val hi
  rw [← eq]
  exact hg i

theorem sufficient_iff_interpolates [Finite P] :
    Sufficient r k ↔ Interpolates r k :=
  ⟨Sufficient.interpolate, Interpolates.sufficient⟩

end Klein
