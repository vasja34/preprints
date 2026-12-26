module

public import SmithLayers.Panel

@[expose] public section

noncomputable section
namespace SmithLayers.Weighted
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Integral Finset
open scoped ENNReal

variable {n : ℕ} {Z : Type} [Fintype Z] {G : Type} [AddCommGroup G]

def yVal (x : Cols n Z → G) := -x atHeavy
def zVal (x : Cols n Z → G) := signAt n • (yVal x - x atEmpty)
def moments (x : Cols n Z → G) := moment (2*(n+1)) (n+1) (extend (middle x))
def tails (x : Cols n Z → G) : Tails Z → G :=
  Sum.elim ![moments x ∅, yVal x, -zVal x] (fun z => x (extra z))

def lowError (x : Cols n Z → G) (I : Low n) :=
  x (.inl I) - solvedLow n (yVal x) (zVal x) I.val

def tagError (f : ℕ → Z → ℤ) (x : Cols n Z → G) (T : LowerTags n) :=
  moments x T.val + value n f (tails x) T.val.card

def extract (n : ℕ) (f : ℕ → Z → ℤ) (G : Type) [AddCommGroup G] (x : Cols n Z → G) :
    Reduced n Z → G :=
  Sum.elim (Sum.elim (lowError x) (tagError f x))
    (Sum.elim (fun T => moments x T.val) (tails x))

theorem tail_value (f : ℕ → Z → ℤ) (x : Cols n Z → G) (d : ℕ) :
    value n f (tails x) d = heavyTail n (yVal x) (zVal x) d + columnStat f x d := by
  simp [value, tails, heavyTail, last, columnStat, sub_eq_add_neg]

omit [Fintype Z] in
theorem zero_lows (x : Cols n Z → G) :
    (∀ I : Mask, I ⊆ lights n → I.card ≤ n →
        input x I = solvedLow n (yVal x) (zVal x) I) ↔ ∀ J : Low n, lowError x J = 0 := by
  constructor
  · intro h J
    obtain ⟨a,_,c⟩ := is_short.mp J.property
    simpa only [input,J.property,↓reduceDIte,lowError,sub_eq_zero] using h J.val a c
  intro h I s c
  rcases eq_empty_or_nonempty I with e|u
  · subst I
    rw [input_empty]
    exact (solve_constant _ _ _).symm
  let J : Low n := ⟨I,is_short.mpr ⟨s,u,c⟩⟩
  have a := h J
  rw [input, dite_eq_left J.property]
  exact sub_eq_zero.mp a

theorem zero_tags (f : ℕ → Z → ℤ) (x : Cols n Z → G) :
    pivots (n+1) (moments x) (value n f (tails x)) ↔
      ∀ T : LowerTags n, tagError f x T = 0 := by
  constructor
  · intro h T
    obtain ⟨a,u⟩ := mem_erase.mp T.property
    obtain ⟨s,g,c⟩ := is_tag.mp u
    exact eq_neg_iff_add_eq_zero.mp (h T.val s g (card_pos.mpr (ne_empty_iff_nonempty.mp a))
      (Nat.lt_succ_of_le c))
  intro h T s g p c
  exact eq_neg_iff_add_eq_zero.mpr (h ⟨T,mem_erase.mpr ⟨(card_pos.mp p).ne_empty,
    is_tag.mpr ⟨s,g,Nat.le_of_lt_succ c⟩⟩⟩)

theorem reduction_test (f : ℕ → Z → ℤ) (x : Cols n Z → G) :
    act (cut n f) x = 0 ↔
      (∀ u : Pivots n, extract n f G x (.inl u) = 0) ∧ act (panel n f) (tails x) = 0 := by
  simp only [cut_test, weighted_equations, input_empty, panel_test, Sum.forall]
  have e : (fun d => heavyTail n (yVal x) (zVal x) d + columnStat f x d) =
      value n f (tails x) := (funext (tail_value f x)).symm
  change ((∀ I, I ⊆ lights n → I.card ≤ n → input x I = solvedLow n (yVal x) (zVal x) I) ∧
    pivots (n+1) (moments x) (fun d => heavyTail n (yVal x) (zVal x) d + columnStat f x d) ∧
    reduced (n+1) (moments x ∅) (fun d => heavyTail n (yVal x) (zVal x) d + columnStat f x d))
      ↔ _
  rw [e, zero_lows, zero_tags, ← and_assoc]
  rfl

omit [Fintype Z] in
theorem map_moments {H : Type} [AddCommGroup H] (u : G →+ H) (x : Cols n Z → G)
    (T : Mask) : moments (fun b => u (x b)) T = u (moments x T) := by
  rw [moments, moments, moment, moment, map_sum]
  apply sum_congr rfl
  intro R r
  simp only [extend, middle, r, ↓reduceDIte, apply_ite u, map_zero]

theorem extract_natural (n : ℕ) (f : ℕ → Z → ℤ) : Natural (extract n f) := by
  intro G H _ _ u x t
  rcases t with (I|T)|(T|i|z)
  · simp [extract,lowError,solvedLow,zVal,yVal,apply_ite u]
  · simp [extract,tagError,tail_value,map_moments,heavyTail,columnStat,zVal,yVal,map_sum]
  · exact map_moments u x T.val
  · fin_cases i <;> simp [extract,tails,map_moments,yVal,zVal]
  · rfl

theorem extract_separates (f : ℕ → Z → ℤ) (x : Cols n Z → G)
    (e : extract n f G x = 0) : x = 0 := by
  have h (t : Tails Z) : tails x t = 0 := congrFun e (.inr (.inr t))
  have y : yVal x = 0 := h (.inl 1)
  have z : zVal x = 0 := neg_eq_zero.mp (h (.inl 2))
  have a : x atEmpty = 0 := by
    have b := congrArg (fun g => signAt n • g) z
    change signAt n • (signAt n • (yVal x - x atEmpty)) = _ at b
    simpa [sign_twice,y] using b
  have m : ∀ T ∈ tags (2*(n+1)) (n+1), moments x T = 0 := by
    intro T t
    by_cases u : T ∈ tags (2*(n+1)) n
    · by_cases v : T = ∅
      · subst T
        exact h (.inl 0)
      let p : LowerTags n := ⟨T,mem_erase.mpr ⟨v,u⟩⟩
      have l : tagError f x p = 0 := congrFun e (.inl (.inr p))
      simpa [tagError,value,h,p] using l
    exact congrFun e (.inr (.inl ⟨T,mem_sdiff.mpr ⟨t,u⟩⟩))
  have mid := separate le_rfl (extend (middle x)) m
  funext b
  rcases b with J|R|u|u|r
  · have d : lowError x J = 0 := congrFun e (.inl (.inl J))
    simpa [lowError,solvedLow,y,z] using d
  · simpa only [extend, R.property, ↓reduceDIte, middle, Pi.zero_apply] using mid R R.property
  · cases u
    exact a
  · cases u
    exact neg_eq_zero.mp y
  · exact h (.inr r)

variable [DecidableEq Z]

/-- The extraction matrix is invertible over the integers. -/
theorem extract_inverse (n : ℕ) (f : ℕ → Z → ℤ) :
    ∃ V : Matrix (Cols n Z) (Reduced n Z) ℤ,
      V * naturalMatrix (extract n f) = 1 ∧ naturalMatrix (extract n f) * V = 1 := by
  refine left_of_tests (same_columns n Z) ?_
  intro G _ x e
  rw [← (extract_natural n f).matrix] at e
  exact extract_separates f x e

theorem extract_bijective (n : ℕ) (f : ℕ → Z → ℤ) (G : Type) [AddCommGroup G] :
    Function.Bijective (extract n f G) := by
  obtain ⟨V,v,w⟩ := extract_inverse n f
  have r := (extract_natural n f).matrix G
  rw [funext r]
  exact Function.bijective_iff_has_inverse.mpr ⟨act V, fun x => by rw [compose,v,identity],
    fun x => by rw [compose,w,identity]⟩

end SmithLayers.Weighted
