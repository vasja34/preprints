module

public import SmithLayers.Bits

@[expose] public section

noncomputable section
namespace SmithLayers.Tensor
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Integral SmithLayers.Measure SmithLayers.Weighted Finset
open scoped ENNReal

abbrev Labels (n : ℕ) := Cols n Empty
abbrev Outside (n : ℕ) := Labels n ⊕ Labels n
abbrev All (n : ℕ) := Outside n ⊕ Rows n
variable {n : ℕ}

def shortWord (I : Low n) := make n false I.val
def midWord (R : Mid n) := make n false (lights n \ R.val)
def small (n : ℕ) : Labels n → HeavyWord n :=
  Sum.elim shortWord (Sum.elim midWord
    (Sum.elim (fun _ => make n false ∅) (Sum.elim (fun _ => make n true ∅) Empty.elim)))

def high (n : ℕ) := opposite ∘ small n
def outer (n : ℕ) := Sum.elim (small n) (high n)
def warm (I : Low n) := make n true I.val
def central (n : ℕ) : Rows n → HeavyWord n := Sum.elim warm (opposite ∘ warm)
def label (n : ℕ) : All n → HeavyWord n := Sum.elim (outer n) (central n)

theorem lo (I : Low n) : I.val ⊆ lights n ∧ 0 < I.val.card ∧ I.val.card ≤ n :=
  (is_short.mp I.property).imp_right fun t => ⟨card_pos.mpr t.1,t.2⟩

theorem mi (I : Mid n) : I.val ⊆ lights n ∧ I.val.card = n+1 :=
  mem_powersetCard.mp I.property

theorem mid_inv (I : Mid n) : (lights n \ I.val).card = n+1 := by
  rw [card_sdiff_of_subset (mi I).1, (mi I).2,lights,card_range]
  omega

theorem low_wt (I : Low n) : 0 < weight (shortWord I) ∧ weight (shortWord I) ≤ n := by
  simpa only [shortWord,weight_make false (lo I).1,Bool.false_eq_true,↓reduceIte,zero_add]
    using (lo I).2

theorem middle_wt (I : Mid n) : weight (midWord I) = n+1 := by
  simp [midWord,weight_make false (show lights n \ I.val ⊆ lights n from sdiff_subset),mid_inv]

theorem small_wt (b : Labels n) : weight (small n b) ≤ n+1 := by
  rcases b with i|i|_|_|i
  · exact (low_wt i).2.trans (Nat.le_succ _)
  · exact (middle_wt i).le
  · simp [small,weight_make false (empty_subset (lights n))]
  · simp [small,weight_make true (empty_subset (lights n))]
  · cases i

theorem small_onto {w : HeavyWord n} (e : weight w ≤ n+1) : w ∈ Set.range (small n) := by
  have s := leaves_sub w
  rw [weight] at e
  cases t : w none with
  | true =>
    rw [t,ite_eq_left rfl] at e
    have z := card_eq_zero.mp (show (leaves w).card = 0 by omega)
    exact ⟨atHeavy, by rw [← recover w,t,z]; rfl⟩
  | false =>
    simp only [t,Bool.false_eq_true,↓reduceIte,zero_add] at e
    by_cases z : leaves w = ∅
    · exact ⟨atEmpty,by rw [← recover w,t,z]; rfl⟩
    by_cases c : (leaves w).card ≤ n
    · exact ⟨.inl ⟨leaves w,is_short.mpr ⟨s,ne_empty_iff_nonempty.mp z,c⟩⟩,
        by change make n false (leaves w) = w; rw [← t,recover]⟩
    have p : lights n \ leaves w ∈ layer (2*(n+1)) (n+1) := by
      apply mem_powersetCard.mpr
      refine ⟨sdiff_subset,?_⟩
      rw [card_sdiff_of_subset s,lights,card_range]
      omega
    refine ⟨.inr (.inl ⟨_,p⟩),?_⟩
    change make n false (lights n \ (lights n \ leaves w)) = w
    rw [Finset.sdiff_sdiff_eq_self s, ← t, recover]

theorem small_down (n : ℕ) : Down (small n) :=
  fun b _ h => small_onto ((weight_mono h).trans (small_wt b))

theorem small_apart (n : ℕ) : Apart (small n) (small n) := by
  intro b c e
  have a := small_wt b
  rw [e] at a
  have := weight_flip (small n c)
  have := small_wt c
  omega

theorem sum_inj {A B C : Type} {f : A → C} {g : B → C} (l : Function.Injective f)
    (r : Function.Injective g) (d : ∀ i j, f i ≠ g j) : Function.Injective (Sum.elim f g) := by
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (l e)
  · exact (d i j e).elim
  · exact (d j i e.symm).elim
  exact congrArg Sum.inr (r e)

theorem short_inj : Function.Injective (shortWord (n:=n)) := by
  intro i j e
  have h := congrArg leaves e
  rw [shortWord,shortWord,leaves_make false (lo i).1, leaves_make false (lo j).1] at h
  exact Subtype.ext h

theorem mid_inj : Function.Injective (midWord (n:=n)) := by
  intro i j e
  have h := congrArg leaves e
  simp only [midWord,leaves_make false (show lights n \ i.val ⊆ lights n from sdiff_subset),
    leaves_make false (show lights n \ j.val ⊆ lights n from sdiff_subset)] at h
  exact Subtype.ext (by rw [← Finset.sdiff_sdiff_eq_self (mi i).1,h,Finset.sdiff_sdiff_eq_self (mi j).1])



theorem small_inj (n : ℕ) : Function.Injective (small n) := by
  have z := weight_make false (empty_subset (lights n))
  simp only [Bool.false_eq_true, ↓reduceIte,card_empty,zero_add] at z
  apply sum_inj short_inj
  · apply sum_inj mid_inj
    · apply sum_inj (Function.injective_of_subsingleton _)
      · apply sum_inj (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
        rintro _ ⟨⟩
      rintro _ (_|i) e
      · exact Bool.false_ne_true (congrFun e none)
      cases i
    rintro i (_|_|j) e
    · have a := middle_wt i
      rw [e] at a
      change weight (make n false ∅) = _ at a
      omega
    · exact Bool.false_ne_true (congrFun e none)
    · cases j
  rintro i (j|_|_|k) e
  · have a := (low_wt i).2
    have b := middle_wt j
    change shortWord i = midWord j at e
    rw [e] at a
    omega
  · exact (low_wt i).1.ne' ((congrArg weight e).trans z)
  · exact Bool.false_ne_true (congrFun e none)
  · cases k

theorem warm_inj : Function.Injective (warm (n:=n)) := by
  intro i j e
  have h := congrArg leaves e
  rw [warm,warm,leaves_make true (lo i).1,leaves_make true (lo j).1] at h
  exact Subtype.ext h

theorem centre_bounds (i : Rows n) :
    n+1 < weight (central n i) ∧ weight (central n i) < 2*(n+1) := by
  have h (j : Low n) : n+1 < weight (warm j) ∧ weight (warm j) < 2*(n+1) := by
    rw [warm,weight_make true (lo j).1,ite_eq_left rfl]
    have := (lo j).2
    omega
  rcases i with i|i
  · exact h i
  · change n+1 < weight (opposite (warm i)) ∧ weight (opposite (warm i)) < _
    have := weight_flip (warm i)
    have := h i
    omega

theorem label_inj (n : ℕ) : Function.Injective (label n) := by
  apply sum_inj (joint (small_inj n) (small_inj n) (small_apart n))
  · apply sum_inj warm_inj (opposite_inj.comp warm_inj)
    intro i j e
    exact Bool.false_ne_true (congrFun e none).symm
  rintro (i|i) j e
  · exact (centre_bounds j).1.not_ge (e ▸ small_wt i)
  · have b := centre_bounds j
    change opposite (small n i) = _ at e
    have a := weight_flip (small n i)
    rw [e] at a
    have := small_wt i
    omega



theorem warm_onto {w : HeavyWord n} (t : w none = true)
    (a : n+1 < weight w) (b : weight w < 2*(n+1)) :
    ∃ i : Low n, warm i = w := by
  rw [weight,t,ite_eq_left rfl] at a b
  refine ⟨⟨leaves w,is_short.mpr ⟨leaves_sub w,card_pos.mp (by omega),by omega⟩⟩,?_⟩
  change make n true (leaves w) = w
  rw [← t,recover]

theorem label_onto (n : ℕ) : Function.Surjective (label n) := by
  intro w
  have s := weight_flip w
  by_cases a : weight w ≤ n+1
  · obtain ⟨x,e⟩ := small_onto a
    exact ⟨.inl (.inl x),e⟩
  by_cases b : weight (opposite w) ≤ n+1
  · obtain ⟨x,e⟩ := small_onto b
    exact ⟨.inl (.inr x),(congrArg opposite e).trans (opposite_twice w)⟩
  by_cases c : w none = true
  · obtain ⟨x,e⟩ := warm_onto c (by omega) (by omega)
    exact ⟨.inr (.inl x),e⟩
  have t : opposite w none = true := by simp [opposite,c]
  obtain ⟨x,e⟩ := warm_onto t (by omega) (by omega)
  exact ⟨.inr (.inr x),(congrArg opposite e).trans (opposite_twice w)⟩

def labelEquiv (n : ℕ) : All n ≃ HeavyWord n :=
  Equiv.ofBijective (label n) ⟨label_inj n,label_onto n⟩

theorem weighted_cuts (n : ℕ) :
    let L := small n
    Retracts (first L) ∧ Retracts (second L) ∧ Retracts (third L) ∧
    Separated (columns (first L)) (columns (second L)) ∧
    Separated (columns (third L)) (columns (first L)) ∧
    Separated (columns (third L)) (columns (second L)) :=
  ⟨(single_cuts (small_inj n)).1, (single_cuts (small_inj n)).2.1,
    (single_cuts (small_inj n)).2.2, pair_cuts (small_inj n) (small_down n) (small_apart n)⟩


end SmithLayers.Tensor
