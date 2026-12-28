module

public import FiniteMarks.Survival

@[expose] public section
noncomputable section
namespace FiniteMarks

open Set

variable {Y : Type*}

def quiet (step : ℕ → Prop) := ∃ n : ℕ, ∀ m ≥ n, ¬step m

-- Prime i has index i+1. At level n the extra stream uses prime index n+1.
def active (A : ℕ → Set Y) (B : ℕ → ℕ → Set Y) (y : Y) (i n : ℕ) :=
  y ∉ A n ∧ (i = n ∨ (i < n ∧ y ∉ B i n))

theorem at_prime {A : ℕ → Set Y} {B : ℕ → ℕ → Set Y} (hb : ∀ i, Monotone (B i))
    (included : ∀ i, (⋃ n, A n) ⊆ ⋃ n, B i n) (y : Y) (i : ℕ) :
    quiet (active A B y i) ↔ y ∈ ⋃ n, B i n := by
  constructor
  · rintro ⟨N,hN⟩
    by_contra no
    apply hN (N+i+1) (by omega)
    refine ⟨fun a => no (included i (mem_iUnion.mpr ⟨_,a⟩)),Or.inr ⟨by omega,?_⟩⟩
    exact fun b => no (mem_iUnion.mpr ⟨_,b⟩)
  intro h
  obtain ⟨n,hn⟩ := mem_iUnion.mp h
  refine ⟨n+i+1,?_⟩
  rintro m hm ⟨_,eq|⟨_,bad⟩⟩
  · omega
  exact bad (hb i (show n ≤ m by omega) hn)

theorem global_stop {A : ℕ → Set Y} (B : ℕ → ℕ → Set Y) (ha : Monotone A) (y : Y) :
    quiet (fun n => ∃ i, active A B y i n) ↔ y ∈ ⋃ n, A n := by
  constructor
  · rintro ⟨n,hn⟩
    by_contra no
    exact hn n le_rfl ⟨n,(fun a => no (mem_iUnion.mpr ⟨n,a⟩)),Or.inl rfl⟩
  intro h
  obtain ⟨n,hn⟩ := mem_iUnion.mp h
  refine ⟨n,?_⟩
  rintro m nm ⟨i,a,_⟩
  exact a (ha nm hn)

theorem on_image {A : ℕ → Set Y} {B : ℕ → ℕ → Set Y}
    (ha : Monotone A) (hb : ∀ i, Monotone (B i))
    (included : ∀ i, (⋃ n, A n) ⊆ ⋃ n, B i n) (y : Y)
    (finite : Prop) (loss : ℕ → ℕ → ℝ)
    (built : quiet (fun n => ∃ i, active A B y i n) → finite)
    (charged : finite → ∃ M : ℝ, ∀ i k, loss i k ≤ M)
    (stop : ∀ i, quiet (active A B y i) → ∃ M : ℝ, ∀ k, loss i k ≤ M)
    (stay : ∀ i, ¬quiet (active A B y i) → escapes (loss i))
    (fresh : ∀ n, y ∉ A n → ∃ k, (n:ℝ) ≤ loss n k) :
    (finite ↔ y ∈ ⋃ n, A n) ∧
      ∀ i, (∃ M : ℝ, ∀ k, loss i k ≤ M) ↔ y ∈ ⋃ n, B i n := by
  constructor
  · constructor
    · intro fin
      obtain ⟨M,h⟩ := charged fin
      obtain ⟨n,hn⟩ := exists_nat_gt M
      by_contra no
      obtain ⟨k,hk⟩ := fresh n (fun a => no (mem_iUnion.mpr ⟨n,a⟩))
      exact hn.not_ge (hk.trans (h n k))
    exact fun inside => built ((global_stop B ha y).mpr inside)
  intro i
  rw [← at_prime hb included]
  exact ⟨fun bounded => Classical.byContradiction fun no => no_cap (stay i no) bounded,stop i⟩

theorem compact_tests [TopologicalSpace Y] {U : Type*} [TopologicalSpace U] [CompactSpace U]
    (d : ℕ → Y × U → ℝ) (cont : ∀ k, Continuous (d k)) :
    IsGδ {x : Y | ∀ u : U, escapes (fun k => d k (x,u))} := by
  let Z := fun n : ℕ => {p : Y × U | ∀ k, d k p ≤ (n:ℝ)}
  have closed (n : ℕ) : IsClosed (Z n) := by
    simp only [Z,Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le (cont k) continuous_const
  have eq : {x : Y | ∀ u : U, escapes (fun k => d k (x,u))} =
      ⋂ n : ℕ, (Prod.fst '' Z n)ᶜ := by
    ext x
    constructor
    · intro h
      refine mem_iInter.mpr fun n => ?_
      rintro ⟨⟨a,u⟩,all,e⟩
      change a = x at e
      subst a
      obtain ⟨k,gt⟩ := h u n
      exact gt.not_ge (all k)
    intro h u M
    obtain ⟨n,hn⟩ := exists_nat_gt M
    by_contra! none
    apply mem_iInter.mp h n
    exact ⟨(x,u),fun k => (none k).trans hn.le,rfl⟩
  rw [eq]
  exact IsGδ.iInter fun n => (isClosedMap_fst_of_compactSpace _ (closed n)).isOpen_compl.isGδ

end FiniteMarks
