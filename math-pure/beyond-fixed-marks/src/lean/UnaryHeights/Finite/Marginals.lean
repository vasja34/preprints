module

public import UnaryHeights.Finite.Local

@[expose] public section

/-! Why the law of a single named cut matters. Arbitrary choices of names
on the very same underlying module can give proper domination. -/

noncomputable section
namespace HeightTest.Level
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison LocalExtensions
open scoped ENNReal

variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (n : ℕ)
variable {i j : Type} [Fintype i] [Fintype j]

theorem marginal (a : Label) :
    weight A p n (.gen a) = n * num A (.gen a) := by
  have r : Represents n (.gen a) (.seed n (.gen a)) := fun C l => named_lift C l n a
  rw [weight_height A p n r, Word.closed_form, sub_add_cancel]

theorem named_equal (B : ArithmeticGaussianGeometry) (a : Label) :
    weight A p n (.gen a) = weight B p n (.gen a) := by
  have e : num A (.gen a) = num B (.gen a) :=
    (A.toGaussianGeometry.step_eq_norm a.1.property a.2).trans
      (B.toGaussianGeometry.step_eq_norm a.1.property a.2).symm
  rw [marginal, marginal, e]

theorem zero_table (e : Formula i) : weight A p 0 e = 0 := by
  obtain ⟨x,h,r⟩ := to_word 0 e
  obtain ⟨l,u⟩ := interval h A p
  rw [Nat.cast_zero,s_identity h_ss_identity_mem] at l
  rw [weight_height A p 0 r, Word.height, le_antisymm u l, Nat.cast_zero,
    zero_mul, add_zero]
  exact sub_self _

theorem measured_pair (e : Formula i) (f : Formula j) (t : Matrix j i ℤ) :
    weight A p n ((e.map t).sup f) + weight A p n (e.inf (f.comap t)) =
      weight A p n e + weight A p n f := by
  obtain ⟨x,_,u⟩ := to_word n e
  obtain ⟨y,_,v⟩ := to_word n f
  rw [weight_height A p n (u.add v t), weight_height A p n (u.cut v t),
    weight_height A p n u, weight_height A p n v]
  linarith only [Word.conservation A p t x y]

theorem increasing {M : SubmoduleSystem.{0} ℤ} {U V : Label → M.Sub Unit}
    (h : ∀ a, U a ≤ V a) (e : Formula i) :
    SubmoduleEval.eval (M := M) U e ≤ SubmoduleEval.eval (M := M) V e := by
  induction e with
  | gen a => exact h a
  | bot => exact le_rfl
  | sup _ _ l r => exact sup_le_sup l r
  | inf _ _ l r => exact inf_le_inf l r
  | map t _ l => exact mono_identity t l
  | comap t _ l => exact monotone_setoid t l

def arbitrary (U : Label → (Q A p 1).Sub Unit) (e : Formula Unit) : ℝ :=
  ((Q A p 1).rel (SubmoduleEval.eval (M := (Q A p 1).toSubmoduleSystem) U e) ⊥).toReal

theorem bad_names :
    ∃ U V : Label → (Q A p 1).Sub Unit,
    (∀ (e : Formula Unit) (r : ℚ), (r : ℝ) < arbitrary A p U e →
      (r : ℝ) < arbitrary A p V e) ∧
    (∀ a : Label, arbitrary A p U (.gen a) = 0 ∧ arbitrary A p V (.gen a) = 1) := by
  have f : (Q A p 1).rel (⊤ : (Q A p 1).Sub Unit) ⊥ = 1 :=
    (Depth.length (place A p) 1).trans (Nat.cast_one)
  refine ⟨fun _ => ⊥, fun _ => ⊤, ?_, ?_⟩
  · intro e r m
    apply m.trans_le
    apply ENNReal.toReal_mono
    · exact ne_top_of_le_ne_top (f.trans_ne ENNReal.one_ne_top) ((Q A p 1).rel_bound_enn_real le_top _)
    exact (Q A p 1).rel_bound_enn_real (increasing (fun _ => bot_le) e) _
  · intro a
    change ((Q A p 1).rel (⊥ : (Q A p 1).Sub Unit) ⊥).toReal = 0 ∧
      ((Q A p 1).rel (⊤ : (Q A p 1).Sub Unit) ⊥).toReal = 1
    rw [(Q A p 1).rel_eq_zero_of_le le_rfl, f, ENNReal.toReal_zero, ENNReal.toReal_one]
    exact ⟨rfl,rfl⟩

end HeightTest.Level
