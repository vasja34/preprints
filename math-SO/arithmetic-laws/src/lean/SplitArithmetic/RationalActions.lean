import SplitArithmetic.Denominators

/-! Literal actions, followed by passage to the rational quotient. -/
namespace SplitArithmetic.Flag
open Matrix Module
variable {ι : Type} {W : Type} [AddCommGroup W] [Module ℚ W]

def includeZ (ι : Type) : Col ι →+ Space ι where
  toFun x := fun i => (x i : ℚ)
  map_zero' := by ext;simp
  map_add' := by intro a b;ext;simp

def view (q : Space ι →ₗ[ℚ] W) := q.toAddMonoidHom.comp (includeZ ι)

variable [Fintype ι] {P M : ArrayZ ι} {q : Space ι →ₗ[ℚ] W} {T : End ℚ W}

def literal (P : ArrayZ ι) (q : Space ι →ₗ[ℚ] W) (T : End ℚ W) :=
  ∃ M : ArrayZ ι, Legal M ∧ (∀ z, Bag z → M *ᵥ (P *ᵥ z) = P *ᵥ (M *ᵥ z)) ∧
    ∀ z, Bag z → view q (M *ᵥ z) = T (view q z)

variable [DecidableEq ι]

theorem integer_column (M : ArrayZ ι) (x : Col ι) :
    includeZ ι (M *ᵥ x) = rational M (includeZ ι x) := by
  funext i
  change ((∑ j,M i j * x j : ℤ):ℚ) = ∑ j, (M i j:ℚ)*(x j:ℚ)
  simp

theorem respects_split (u : QuotientData (rationalB P) q) (x : Col ι) :
    view q (P *ᵥ x) = view q x := by
  have e := killed u (includeZ ι x)
  rw [rationalB,LinearMap.sub_apply, map_sub,sub_eq_zero] at e
  change q (includeZ ι (P *ᵥ x)) = q (includeZ ι x)
  rw [integer_column]
  exact e.symm

theorem rational_action (u : literal P q T) :
    ∃ M : ArrayZ ι, M*P=P*M ∧ ∀ x, q (rational M x) = T (q x) := by
  obtain ⟨M,_,e,t⟩ := u
  have w : q ∘ₗ rational M = T ∘ₗ q := by
    apply (Pi.basisFun ℚ ι).ext
    intro i
    have a : includeZ ι (piece i) = Pi.basisFun ℚ ι i := by
      ext j
      simp [includeZ,piece_at,Pi.single_apply]
    rw [← a, LinearMap.comp_apply,LinearMap.comp_apply,← integer_column]
    exact t _ (piece_bag _)
  exact ⟨M,commutes_at_once.mp e,LinearMap.congr_fun w⟩

theorem signed_action [Nonempty ι] (s : Sheet P) (c : QuotientData (rationalB P) q)
    (v : M*P=P*M) (a : ∀ x, q (rational M x) = T (q x)) : literal P q T := by
  obtain ⟨N,n,e,t⟩ := repair s (view q) (respects_split c) v
  refine ⟨N,positive_legal n,commutes_at_once.mpr e,fun z _ => (t z).trans ?_⟩
  change q (includeZ ι (M *ᵥ z)) = T (q (includeZ ι z))
  rw [integer_column,a]

theorem quotient_order [Nonempty ι] (s : Sheet P) (c : QuotientData (rationalB P) q) :
    literal P q T ↔ ∃ M : ArrayZ ι, M*P=P*M ∧ ∀ x, q (rational M x) = T (q x) :=
  ⟨rational_action,fun ⟨_,p,v⟩ => signed_action s c p v⟩

end SplitArithmetic.Flag
