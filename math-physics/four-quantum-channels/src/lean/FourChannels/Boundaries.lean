module

public import FourChannels.Families
public import FourChannels.Sharpness

@[expose] public section
noncomputable section

namespace FourChannels
open Matrix Kind Finset
open scoped ComplexOrder MatrixOrder

variable {D : Type} [Fintype D] [DecidableEq D]

/-- A common random choice is made once for the whole word. -/
def shared (D : Type) [Fintype D] [DecidableEq D] : Chain D :=
  fun k => partialDephase (Word D k)

theorem halfway (X : Mat D) (a b : D) :
    operate (partialDephase D) X a b = if a = b then X a b else X a b / 2 := by
  have f := (action_formulas X).1
  have g := (action_formulas X).2.1
  have h : operate (partialDephase D) X a b =
      (operate (standard D identity) X a b + operate (standard D dephase) X a b)/2 := by
    simp only [operate_entry,partialDephase,mix,div_mul_eq_mul_div,add_mul,
      ← sum_div,sum_add_distrib]
  rw [h,f,g,Matrix.diagonal_apply]
  split
  · subst b; ring
  · rw [add_zero]

def discard (m n : ℕ) (X : Mat (Word D (m+n))) : Mat (Word D m) :=
  Matrix.of fun a b => ∑ v : Word D n,
    X (Fin.appendEquiv m n (a,v)) (Fin.appendEquiv m n (b,v))

theorem shared_marginal (m n : ℕ) (X : Mat (Word D (m+n))) :
    discard m n (operate (shared D (m+n)) X) = operate (shared D m) (discard m n X) := by
  ext a b : 1
  by_cases h : a = b <;> simp [discard, shared, halfway, h, sum_div]

theorem shared_base : shared D 1 = power (partialDephase D) 1 := by
  funext x
  rw [power_one]
  have e (a b : Word D 1) : a = b ↔ a 0 = b 0 :=
    (singletonWord D).injective.eq_iff.symm
  simp only [shared,partialDephase,mix,standard,Quad.map,e]
  congr 3

theorem shared_level [Nonempty D] (k : ℕ) :
    Channel (shared D k) ∧ ∀ p, Covariant (shared D k) p := by
  refine ⟨mix_channel (standard_channel _) (standard_channel _),fun p x => ?_⟩
  unfold shared partialDephase mix
  rw [standard_covariant _ p x,standard_covariant _ p x]

theorem shared_not_product [Nontrivial D] : ¬ Family (partialDephase D) (shared D) := by
  obtain ⟨a,b,hn⟩ := exists_pair_ne D
  let x : Quad (Word D 2) := ⟨fun _ => a,fun _ => b,fun _ => a,fun _ => b⟩
  intro h
  have f := congrFun ((family_iff _ _).mp h 2 (by decide)) x
  rw [power,Fin.prod_univ_two] at f
  norm_num [x,shared,partialDephase,mix,standard,Quad.map,funext_iff,hn] at f

theorem correlation_boundary [Nontrivial D] :
    shared D 1 = power (partialDephase D) 1 ∧
    (∀ k, Channel (shared D k) ∧ ∀ p, Covariant (shared D k) p) ∧
    (∀ m n X, discard m n (operate (shared D (m+n)) X) =
      operate (shared D m) (discard m n X)) ∧
    ¬ Family (partialDephase D) (shared D) ∧ ¬ Listed (partialDephase D) :=
  ⟨shared_base,shared_level,shared_marginal,shared_not_product,one_obstruction.2.2⟩

def transposeTable (D : Type) [DecidableEq D] : Table D :=
  fun x => if x.a = x.j ∧ x.b = x.i then 1 else 0

theorem transpose_action (X : Mat D) : operate (transposeTable D) X = Xᵀ := by
  ext a b : 1
  simp [operate_entry,transposeTable,ite_and]

omit [Fintype D] in
theorem transpose_universal : Universal (transposeTable D) := by
  have e (k : ℕ) : power (transposeTable D) k = transposeTable (Word D k) := by
    funext x
    simp only [power,Quad.map,transposeTable]
    erw [product_indicator]
    simp [forall_and,funext_iff]
  intro k _ p x
  rw [e]
  simp [transposeTable,Quad.map]

theorem positivity_boundary [Nontrivial D] :
    (∀ X : Mat D, X.PosSemidef → (operate (transposeTable D) X).PosSemidef) ∧
      TP (transposeTable D) ∧ Universal (transposeTable D) ∧ ¬ CP (transposeTable D) ∧
      ¬ Listed (transposeTable D) := by
  have tp : TP (transposeTable D) := (tp_iff_trace _).mpr fun X => by
    rw [transpose_action, trace_transpose]
  have bad : ¬ Channel (transposeTable D) := by
    obtain ⟨a,b,hn⟩ := exists_pair_ne D
    intro h
    have e := h.row_le a b b a
    norm_num [transposeTable,Quad.diag,hn] at e
  exact ⟨fun X h => by rw [transpose_action]; exact h.transpose,tp,transpose_universal,
    fun h => bad ⟨(cp_iff_choi _).mp h,tp⟩,fun ⟨e,h⟩ => bad (h.symm ▸ standard_channel e)⟩

end FourChannels
