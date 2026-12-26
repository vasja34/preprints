module

public import SmithLayers.Bier

@[expose] public section

noncomputable section
namespace SmithLayers.Weighted
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Integral Finset
open scoped ENNReal

/-! Coordinates of the original matrix. Here r = n + 1 and the light
positions run from 0 through 2r − 1. -/

abbrev lights (n : ℕ) := range (2*(n+1))
def short (n : ℕ) := (range n).biUnion (fun i => (lights n).powersetCard (i+1))
abbrev Low (n : ℕ) := ↥(short n)
abbrev Mid (n : ℕ) := ↥(layer (2*(n+1)) (n+1))
abbrev Rows (n : ℕ) := Low n ⊕ Low n
abbrev Cols (n : ℕ) (Z : Type) := Low n ⊕ Mid n ⊕ Unit ⊕ Unit ⊕ Z

def levels (n : ℕ) := ∑ d ∈ range n, (2*(n+1)).choose (d+1)

variable {n : ℕ} {Z : Type} {G : Type} [AddCommGroup G]

theorem is_short {S : Mask} : S ∈ short n ↔ S ⊆ lights n ∧ S.Nonempty ∧ S.card ≤ n := by
  simp only [short, mem_biUnion, mem_range, mem_powersetCard, ← card_pos]
  constructor
  · rintro ⟨i,h,s,e⟩
    exact ⟨s,by omega,by omega⟩
  · rintro ⟨s,a,b⟩
    exact ⟨S.card-1, by omega, s, by omega⟩

theorem levels_disjoint (n : ℕ) : Set.PairwiseDisjoint (↑(range n) : Set ℕ)
    (fun i => (lights n).powersetCard (i+1)) := by
  intro i _ j _ e
  refine Finset.disjoint_left.mpr ?_
  intro X hi hj
  exact e (Nat.succ.inj ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2))

theorem low_count (n : ℕ) : Fintype.card (Low n) = levels n := by
  rw [Fintype.card_coe, short, card_biUnion (levels_disjoint n)]
  simp [levels,lights]

theorem mid_count (n : ℕ) : Fintype.card (Mid n) = (2*(n+1)).choose (n+1) := by
  simp [Mid,layer]

theorem shape (n : ℕ) (Z : Type) [Fintype Z] :
    Fintype.card (Rows n) = 2 * levels n ∧
    Fintype.card (Cols n Z) = levels n + (2*(n+1)).choose (n+1) + 2 + Fintype.card Z := by
  simp only [Rows,Cols,Fintype.card_sum,Fintype.card_unit,low_count,mid_count]
  omega

def atEmpty : Cols n Z := .inr (.inr (.inl ()))
def atHeavy : Cols n Z := .inr (.inr (.inr (.inl ())))
def extra (z : Z) : Cols n Z := .inr (.inr (.inr (.inr z)))

def input (x : Cols n Z → G) (J : Mask) :=
  if h : J ∈ short n then x (.inl ⟨J,h⟩) else x atEmpty

def middle (x : Cols n Z → G) (R : Mid n) := x (.inr (.inl R))

def columnStat [Fintype Z] (f : ℕ → Z → ℤ) (x : Cols n Z → G) (d : ℕ) :=
  ∑ z, f d z • x (extra z)

def cut (n : ℕ) (f : ℕ → Z → ℤ) : Matrix (Rows n) (Cols n Z) ℤ :=
  Matrix.of (Sum.elim
    (fun I => Sum.elim (fun J => if J.val ⊆ I.val then 1 else 0)
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun _ => 0)))))
    (fun Y => Sum.elim (fun J => if J.val ⊆ lights n \ Y.val then 1 else 0)
      (Sum.elim (fun R => if Y.val ⊆ R.val then 1 else 0)
        (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 0) (f Y.val.card))))))

omit [AddCommGroup G] in
theorem input_empty (x : Cols n Z → G) : input x ∅ = x atEmpty := by
  simp [input, is_short]

theorem low_aggregate (x : Cols n Z → G) (S : Mask) (s : S ⊆ lights n) :
    lowSum n (input x) S =
      (∑ J : Low n, if J.val ⊆ S then x (.inl J) else 0) + x atEmpty := by
  rw [lowSum, sum_range_succ', powersetCard_zero, sum_singleton, input_empty]
  congr 1
  have f (J : Low n) : x (.inl J) = input x J.val := by
    simp only [input, J.property, ↓reduceDIte]
  simp_rw [f]
  rw [show (∑ J : Low n, if J.val ⊆ S then input x J.val else 0) =
      ∑ J ∈ short n, if J ⊆ S then input x J else 0 from
        sum_coe_sort (short n) (fun J => if J ⊆ S then input x J else 0),
    short, sum_biUnion (levels_disjoint n)]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter]
  congr 1
  ext J
  simp only [mem_filter, mem_powersetCard]
  exact ⟨fun a => ⟨⟨a.1.trans s,a.2⟩,a.1⟩, fun a => ⟨a.2,a.1.2⟩⟩

theorem low_whole (X : Mask → G) (S : Mask) (c : S.card ≤ n) :
    lowSum n X S = ∑ J ∈ S.powerset, X J := by
  rw [lowSum, sum_powerset]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ c))
  intro i _ a
  have e : S.powersetCard i = ∅ := powersetCard_eq_empty.mpr (by
    rw [mem_range] at a
    omega)
  rw [e, sum_empty]

variable [Fintype Z]

theorem heavy_value (f : ℕ → Z → ℤ) (x : Cols n Z → G) (I : Low n) :
    act (cut n f) x (.inl I) = (∑ J ∈ I.val.powerset, input x J) + x atHeavy := by
  obtain ⟨s,_,c⟩ := is_short.mp I.property
  rw [← low_whole _ _ c, low_aggregate _ _ s]
  simp [act, cut, Fintype.sum_sum_type, atHeavy, atEmpty, ite_smul, add_assoc]

theorem cold_value (f : ℕ → Z → ℤ) (x : Cols n Z → G) (Y : Low n) :
    act (cut n f) x (.inr Y) =
      moment (2*(n+1)) (n+1) (extend (middle x)) Y.val +
        (lowSum n (input x) (lights n \ Y.val) + columnStat f x Y.val.card) := by
  have e : moment (2*(n+1)) (n+1) (extend (middle x)) Y.val =
      ∑ R : Mid n, if Y.val ⊆ R.val then middle x R else 0 := by
    rw [moment, ← sum_attach]
    refine sum_congr rfl fun R _ => ?_
    simp only [extend,R.property,↓reduceDIte]
  rw [low_aggregate _ _ sdiff_subset,e]
  simp [act, cut, Fintype.sum_sum_type, atEmpty, ite_smul, columnStat,
    extra, middle, add_assoc]
  exact add_left_comm _ _ _

theorem cut_test (f : ℕ → Z → ℤ) (x : Cols n Z → G) :
    act (cut n f) x = 0 ↔
      original n (input x) (extend (middle x)) (-(x atHeavy)) (columnStat f x) := by
  constructor
  · intro e
    constructor
    · intro I s a b
      have t := congrFun e (.inl ⟨I,is_short.mpr ⟨s,a,b⟩⟩)
      rw [heavy_value] at t
      exact eq_neg_of_add_eq_zero_left t
    intro d a b Y y
    obtain ⟨s,c⟩ := mem_powersetCard.mp y
    let z : Low n := ⟨Y,is_short.mpr ⟨s,card_pos.mp (c ▸ a),by omega⟩⟩
    have t := congrFun e (.inr z)
    rw [cold_value] at t
    simpa only [z,c, Pi.zero_apply,lights] using t
  rintro ⟨u,v⟩
  funext i
  cases i with
  | inl I =>
    obtain ⟨s,a,c⟩ := is_short.mp I.property
    rw [heavy_value, u _ s a c, neg_add_cancel]
    rfl
  | inr Y =>
    obtain ⟨s,a,c⟩ := is_short.mp Y.property
    rw [cold_value]
    exact v _ (card_pos.mpr a) (Nat.lt_succ_of_le c) _ (mem_powersetCard.mpr ⟨s,rfl⟩)

end SmithLayers.Weighted
