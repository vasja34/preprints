module

public import SmithEntropy.Profile

@[expose] public section
noncomputable section

/-! At any single affordable prime power, two cyclic quotients agree at every other address. A fixed schedule has to separate that pair. -/

namespace SmithEntropy.Layers

open Function Finset
variable {B r : ℕ} {x y : Profile}

def Separates (B r : ℕ) (S : Finset Query) : Prop :=
  ∀ x y, Valid B r x → Valid B r y → (∀ q ∈ S, x q = y q) → x = y

theorem differ_at {p : Prime} {k : ℕ} {q : Query} (h : q ≠ (p,k)) :
    declared p k q = declared p (k+1) q := by
  rcases q with ⟨l,j⟩
  simp [declared];grind

theorem differ (p : Prime) (k : ℕ) : declared p k ≠ declared p (k+1) := by
  intro h
  have e := congrFun h (p,k)
  simp [declared] at e

theorem fixed_iff (hr : 0 < r) (S : Finset Query) :
    Separates B r S ↔ grid B ⊆ S := by
  constructor
  · intro h q hq
    by_contra ne
    rcases q with ⟨p,k⟩
    have b : p.val ^ (k+1) ≤ B := (mem_grid _).mp hq
    exact differ p k (h _ _
      (cyclic ((Nat.pow_le_pow_right p.property.pos (Nat.le_succ k)).trans b) hr)
      (cyclic b hr) (fun _ hj => differ_at (by rintro rfl; contradiction)))
  · intro h a b ha hb same
    ext1 q
    by_cases e : q ∈ grid B
    · exact same q (h e)
    · rw [ha.outside e,hb.outside e]

theorem fixed_optimum (B : ℕ) (hr : 0 < r) :
    IsLeast {n | ∃ s : List Query, s.length ≤ n ∧ Separates B r s.toFinset} (grid B).card := by
  refine ⟨⟨(grid B).toList,by simp,by simp [fixed_iff hr]⟩,?_⟩
  rintro n ⟨s,c,t⟩
  exact (card_le_card ((fixed_iff hr _).mp t)).trans (s.toFinset_card_le.trans c)

theorem primes_size (B : ℕ) : (primes B).card = Nat.primeCounting B := by
  rw [primes,card_subtype,filter_eq_self.mpr (fun _ h => (Nat.mem_primesLE.mp h).2),
    Nat.primesLE_card_eq_primeCounting]

end SmithEntropy.Layers
