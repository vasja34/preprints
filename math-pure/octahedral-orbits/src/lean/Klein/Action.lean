import Klein.Observation
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-! The exact tuple definition, the four-element test, and its strict lower test. -/
namespace Klein
open MulAction
universe u v
variable {G : Type u} {X : Type v} [Group G] [MulAction G X]

def Step (g : G) (p : X × X) : Prop := g • p.1 = p.2

/-- The positions are chosen without replacement. Values may repeat. -/
def RCLe (G : Type u) (X : Type v) [Group G] [MulAction G X] (k : ℕ) : Prop :=
  ∀ (n : ℕ), k ≤ n → ∀ x y : Fin n → X,
    (∀ s : Finset (Fin n), s.card = k → ∃ g : G, ∀ i ∈ s, g • x i = y i) →
    ∃ g : G, ∀ i, g • x i = y i

/-- The standard convention starts at two. -/
def ExactThree (G : Type u) (X : Type v) [Group G] [MulAction G X] : Prop :=
  RCLe G X 3 ∧ ¬ RCLe G X 2

theorem rc_iff_sufficient (k : ℕ) :
    RCLe G X k ↔ Sufficient (Step (G:=G) (X:=X)) k :=
  ⟨fun h n hn p loc => h n hn (fun i => (p i).1) (fun i => (p i).2) loc,
   fun h n hn x y loc => h n hn (fun i => (x i,y i)) loc⟩

def PairRule (G : Type u) (X : Type v) [Group G] [MulAction G X] : Prop :=
  ∀ a b : G, ∃ d : G, ∀ x : X,
    ((a • x = x ∨ b • x = x) → d • x = x) ∧ (a • x = b • x → d • x = a • x)

def TripleRule (G : Type u) (X : Type v) [Group G] [MulAction G X] : Prop :=
  ∀ a b c : G, ∃ d : G, ∀ x : X,
    (((a • x = x ∧ b • x = x) ∨ (a • x = x ∧ c • x = x) ∨
      (b • x = x ∧ c • x = x)) → d • x = x) ∧
    ((a • x = b • x ∧ a • x = c • x) → d • x = a • x)

theorem pair_rule [Finite X] : RCLe G X 2 ↔ PairRule G X := by
  rw [rc_iff_sufficient, sufficient_iff_interpolates]
  constructor
  · intro h a b
    obtain ⟨d, hd⟩ := h ![1,a,b]
    refine ⟨d, fun x => ⟨?_, ?_⟩⟩
    · rintro (ha | hb)
      · exact hd (x,x) ⟨2,by intro j hj; fin_cases j <;> simp_all [Step]⟩
      · exact hd (x,x) ⟨1,by intro j hj; fin_cases j <;> simp_all [Step]⟩
    · intro e
      exact hd (x,a • x) ⟨0,by intro j hj; fin_cases j <;> simp_all [Step]⟩
  · intro h w
    obtain ⟨d,hd⟩ := h ((w 0)⁻¹ * w 1) ((w 0)⁻¹ * w 2)
    refine ⟨w 0 * d, ?_⟩
    rintro ⟨x,y⟩ ⟨i,hi⟩
    change ∀ j, j ≠ i → w j • x = y at hi
    change (w 0 * d) • x = y
    rw [mul_smul]
    fin_cases i
    · rw [(hd x).2 (by simp only [mul_smul,hi 1 (by decide),hi 2 (by decide)]),
        mul_smul, smul_inv_smul, hi 1 (by decide)]
    · rw [(hd x).1 (.inr (by rw [mul_smul,hi 2 (by decide),← hi 0 (by decide),inv_smul_smul])),
        hi 0 (by decide)]
    · rw [(hd x).1 (.inl (by rw [mul_smul,hi 1 (by decide),← hi 0 (by decide),inv_smul_smul])),
        hi 0 (by decide)]

theorem triple_rule [Finite X] : RCLe G X 3 ↔ TripleRule G X := by
  rw [rc_iff_sufficient, sufficient_iff_interpolates]
  constructor
  · intro h a b c
    obtain ⟨d, hd⟩ := h ![1,a,b,c]
    refine ⟨d, fun x => ⟨?_, ?_⟩⟩
    · rintro (⟨ha,hb⟩ | ⟨ha,hc⟩ | ⟨hb,hc⟩)
      · exact hd (x,x) ⟨3,by intro j hj; fin_cases j <;> simp_all [Step]⟩
      · exact hd (x,x) ⟨2,by intro j hj; fin_cases j <;> simp_all [Step]⟩
      · exact hd (x,x) ⟨1,by intro j hj; fin_cases j <;> simp_all [Step]⟩
    · rintro ⟨e,f⟩
      exact hd (x,a • x) ⟨0,by intro j hj; fin_cases j <;> simp_all [Step]⟩
  · intro h w
    obtain ⟨d,hd⟩ := h ((w 0)⁻¹ * w 1) ((w 0)⁻¹ * w 2) ((w 0)⁻¹ * w 3)
    refine ⟨w 0 * d, ?_⟩
    rintro ⟨x,y⟩ ⟨i,hi⟩
    change ∀ j, j ≠ i → w j • x = y at hi
    change (w 0 * d) • x = y
    rw [mul_smul]
    have fix (e : (0 : Fin 4) ≠ i) (j : Fin 4) (hj : j ≠ i) :
        ((w 0)⁻¹ * w j) • x = x := by
      rw [mul_smul,hi j hj,← hi 0 e,inv_smul_smul]
    fin_cases i
    · rw [(hd x).2 (by simp only [mul_smul,hi 1 (by decide),hi 2 (by decide),
          hi 3 (by decide),and_self]), mul_smul, smul_inv_smul, hi 1 (by decide)]
    · rw [(hd x).1 (.inr (.inr ⟨fix (by decide) 2 (by decide),fix (by decide) 3 (by decide)⟩)),
        hi 0 (by decide)]
    · rw [(hd x).1 (.inr (.inl ⟨fix (by decide) 1 (by decide),fix (by decide) 3 (by decide)⟩)),
        hi 0 (by decide)]
    · rw [(hd x).1 (.inl ⟨fix (by decide) 1 (by decide),fix (by decide) 2 (by decide)⟩),
        hi 0 (by decide)]

theorem exact_three_iff [Finite X] :
    ExactThree G X ↔ TripleRule G X ∧ ¬ PairRule G X := by
  rw [ExactThree, triple_rule, pair_rule]

end Klein
