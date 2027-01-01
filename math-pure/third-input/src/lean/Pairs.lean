import Std
namespace Pairs

def accepts {V : Type} (A : (V → V) → Prop) (t : V → V) : Prop :=
  ∀ x y : V, ∃ a, A a ∧ a x = t x ∧ a y = t y

def record {V : Type} (A : (V → V) → Prop) (x y u v : V) : Prop :=
  ∃ a, A a ∧ a x = u ∧ a y = v

theorem inclusion {V : Type} {A : (V → V) → Prop} {a : V → V}
    (h : A a) : accepts A a := fun _ _ => ⟨a, h, rfl, rfl⟩

theorem same_record {V : Type} (A : (V → V) → Prop) (x y u v : V) :
    record (accepts A) x y u v ↔ record A x y u v := by
  constructor
  · rintro ⟨t, ht, hu, hv⟩
    obtain ⟨a, ha, hx, hy⟩ := ht x y
    exact ⟨a, ha, hx.trans hu, hy.trans hv⟩
  · rintro ⟨a, ha, hx, hy⟩
    exact ⟨a, inclusion ha, hx, hy⟩

theorem hull_idempotent {V : Type} (A : (V → V) → Prop) (t : V → V) :
    accepts (accepts A) t ↔ accepts A t :=
  ⟨fun h x y => (same_record A x y (t x) (t y)).mp (h x y), fun h => inclusion h⟩

theorem records_iff {V : Type} (A B : (V → V) → Prop) :
    (∀ x y u v, record A x y u v ↔ record B x y u v) ↔
    (∀ t, accepts A t ↔ accepts B t) := by
  constructor
  · intro h t
    exact ⟨fun f x y => (h x y (t x) (t y)).mp (f x y),
           fun f x y => (h x y (t x) (t y)).mpr (f x y)⟩
  · intro h x y u v
    rw [← same_record A, ← same_record B]
    constructor
    · rintro ⟨t, ht, hu, hv⟩
      exact ⟨t, (h t).mp ht, hu, hv⟩
    · rintro ⟨t, ht, hu, hv⟩
      exact ⟨t, (h t).mpr ht, hu, hv⟩

theorem closed_unique {V : Type} (A B : (V → V) → Prop)
    (h : ∀ x y u v, record A x y u v ↔ record B x y u v)
    (ca : ∀ t, accepts A t → A t) (cb : ∀ t, accepts B t → B t) :
    ∀ t, A t ↔ B t := by
  intro t
  have e := (records_iff A B).mp h t
  exact ⟨fun a => cb t (e.mp (inclusion a)), fun b => ca t (e.mpr (inclusion b))⟩

theorem strict_gap {V : Type} (A B : (V → V) → Prop) (t : V → V)
    (h : ∀ x y u v, record A x y u v ↔ record B x y u v)
    (a : A t) (b : ¬ B t) : accepts B t ∧ ¬ B t :=
  ⟨((records_iff A B).mp h t).mp (inclusion a), b⟩

theorem equal_valuations (a : Fin 3 → Int)
    (h : ∀ i j, i ≠ j → 2 ≤ 2 + a i - a j) (i j : Fin 3) :
    a i = a j := by
  by_cases eq : i = j
  · rw [eq]
  · have hij := h i j eq
    have hji := h j i (Ne.symm eq)
    omega
end Pairs
#print axioms Pairs.same_record
#print axioms Pairs.hull_idempotent
#print axioms Pairs.records_iff
#print axioms Pairs.strict_gap
