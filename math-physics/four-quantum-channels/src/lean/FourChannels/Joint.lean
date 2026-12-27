module

public import FourChannels.Ranks

@[expose] public section
noncomputable section

namespace FourChannels.Marked

open Equiv
variable {r k : ℕ}

@[instance_reducible] def asks (u : Words r k) : Setoid (Words r k) :=
  Setoid.ker fun w => w = u

@[instance_reducible] def both (u v : Words r k) : Setoid (Words r k) := asks u ⊓ asks v

theorem asks_iff (u x y : Words r k) : asks u x y ↔ (x = u ↔ y = u) := by
  simp [Setoid.ker_def]

theorem both_iff (u v x y : Words r k) :
    both u v x y ↔ (x = u ↔ y = u) ∧ (x = v ↔ y = v) :=
  Setoid.inf_iff_and.trans (and_congr (asks_iff ..) (asks_iff ..))

theorem both_move (p : Perm (Words r k)) (u v : Words r k) :
    moved p (both u v) = both (p u) (p v) := by
  apply Setoid.ext
  intro x y
  change both u v (p.symm x) (p.symm y) ↔ _
  simp only [both_iff,Equiv.symm_apply_eq]

theorem third_word (h : 3 ≤ Fintype.card (Words r k)) (u v : Words r k) :
    ∃ w, w ≠ u ∧ w ≠ v := by
  have e : ({u,v} : Finset (Words r k)).card < (Finset.univ : Finset (Words r k)).card := by
    rw [Finset.card_univ]
    exact lt_of_le_of_lt (Finset.card_le_two) h
  obtain ⟨w,_,hw⟩ := Finset.exists_mem_notMem_of_card_lt_card e
  exact ⟨w,by simpa using hw⟩

theorem both_below (h : 3 ≤ Fintype.card (Words r k)) {u v : Words r k} (e : u ≠ v) :
    both u v < both u u := by
  rw [both,both,inf_idem]
  apply lt_of_le_not_ge inf_le_left
  intro he
  obtain ⟨w,hw,hv⟩ := third_word h u v
  have a : asks u w v := (asks_iff ..).mpr (by simp [hw,Ne.symm e])
  exact hv ((asks_iff ..).mp (Setoid.inf_iff_and.mp (he a)).2 |>.mpr rfl)

theorem both_nontrivial (h : 3 ≤ Fintype.card (Words r k)) (u v : Words r k) :
    both u v ≠ ⊤ := by
  intro e
  obtain ⟨w,hw,_⟩ := third_word h u v
  have a : both u v w u := by rw [e]; trivial
  exact hw ((both_iff ..).mp a |>.1.mpr rfl)

def probe (ℓ : Nat.Primes) (t : ℝ) (u v : Words r k) := reading ℓ t (both u v)

theorem probe_same (ℓ : Nat.Primes) (t : ℝ) {u v w z : Words r k} (e : u = v ↔ w = z) :
    probe ℓ t u v = probe ℓ t w z := by
  have p : Same (Quad.diag u v) (Quad.diag w z) := by simp [Same,Quad.diag,e]
  obtain ⟨g,hg⟩ := p.extend
  have hu : g u = w := congrArg Quad.a hg
  have hv : g v = z := congrArg Quad.i hg
  rw [probe,probe,← hu,← hv,← both_move,reading_move]

theorem two_values (h : 3 ≤ Fintype.card (Words r k)) (ℓ : Nat.Primes)
    {t : ℝ} (ht : 0 < t) {u v : Words r k} (e : u ≠ v) :
    probe ℓ t u u < probe ℓ t u v :=
  strict_reading ℓ ht (both_below h e) (both_nontrivial h u u)

theorem probe_eq (h : 3 ≤ Fintype.card (Words r k)) (ℓ : Nat.Primes) {t : ℝ} (ht : 0 < t)
    (u v w z : Words r k) : probe ℓ t u v = probe ℓ t w z ↔ (u = v ↔ w = z) := by
  refine ⟨fun a => ?_,probe_same ℓ t⟩
  have b : probe ℓ t u u = probe ℓ t w w := probe_same _ _ (by simp)
  constructor
  · rintro rfl
    by_contra ne
    exact (two_values h ℓ ht ne).ne (b.symm.trans a)
  · rintro rfl
    by_contra ne
    exact (two_values h ℓ ht ne).ne (b.trans a.symm)

theorem zero_probe (h : 3 ≤ Fintype.card (Words r k)) (ℓ : Nat.Primes)
    (u v : Words r k) : probe ℓ 0 u v = 1/2 := zero_reading ℓ (both_nontrivial h u v)

theorem two_word_limit (u v : Words 0 1) : both u v = both u u := by
  have dub (x y : Words 0 1) : x = y ↔ x 0 = y 0 := by
    exact ⟨fun e => congrFun e 0,fun e => funext fun i => by fin_cases i; exact e⟩
  have f : ∀ i j a b : Bit, (i = a ↔ j = a) ↔ (i = b ↔ j = b) := by decide
  apply Setoid.ext
  intro x y
  rw [both_iff,both_iff, dub x u,dub y u,dub x v,dub y v,f _ _ (u 0) (v 0)]

end FourChannels.Marked
