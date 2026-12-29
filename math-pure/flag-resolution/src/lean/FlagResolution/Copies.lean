module

public import FlagResolution.Frontier

/-! # Doubling a draw by direct sum preserves every normalized reading -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window
open Module

def twice {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (a : Flag K V) : Flag K (V × V) where
  atCut x := (a.atCut x).prod (a.atCut x)
  desc := fun _ _ e => Submodule.prod_mono (a.desc e) (a.desc e)
  full := by
    obtain ⟨x,t⟩ := a.full
    exact ⟨x,by rw [t,Submodule.prod_top]⟩
  empty := by
    obtain ⟨x,t⟩ := a.empty
    exact ⟨x,by rw [t,Submodule.prod_bot]⟩
  left x := by
    obtain ⟨y,l,e⟩ := a.left x
    exact ⟨y,l,by rw [e]⟩

def copies (w : Draw) : Draw where
  K := w.K
  V := w.V × w.V
  pos := by rw [finrank_prod]; exact Nat.add_pos_left w.pos _
  A := twice w.A
  B := twice w.B
  C := twice w.C

theorem copies_dim (w : Draw) : (copies w).dim = 2*w.dim := by
  rw [two_mul]
  change finrank w.K (w.V × w.V) = finrank w.K w.V + finrank w.K w.V
  exact finrank_prod

theorem copies_read (w : Draw) (i : Query) : (copies w).read i = w.read i := by
  let cut : Submodule w.K (w.V × w.V) := (copies w).cut i
  have t : cut = (w.cut i).prod (w.cut i) := by
    have diag (U V : Submodule w.K w.V) : U.prod U ⊓ V.prod V = (U ⊓ V).prod (U ⊓ V) :=
      Submodule.prod_inf_prod _ _ _ _
    cases i with
    | A | B | C => rfl
    | AB a b => exact diag (w.A.atCut a) (w.B.atCut b)
    | CA c a => exact diag (w.C.atCut c) (w.A.atCut a)
    | CB c b => exact diag (w.C.atCut c) (w.B.atCut b)
    | T c a b =>
      exact (congrArg ((w.C.atCut c).prod (w.C.atCut c) ⊓ ·)
        (diag (w.A.atCut a) (w.B.atCut b))).trans (diag _ _)
  have e : (copies w).count i = 2*w.count i := by
    change (finrank w.K cut : ℤ) = _
    have l : ∀ S : Submodule w.K (w.V × w.V),
        S = (w.cut i).prod (w.cut i) → finrank w.K S = 2*finrank w.K (w.cut i) := by
      rintro _ rfl
      rw [(Submodule.prodEquiv _ _).finrank_eq,finrank_prod,two_mul]
    rw [l _ t,Draw.count]
    push_cast
    rfl
  rw [Draw.read,copies_dim,e,Draw.read]
  push_cast
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

/-- Double precisely the draws at a chosen dimension. -/
def promote (k : ℕ) (w : Draw) := if w.dim = k then copies w else w

theorem promoted_field (k : ℕ) (w : Draw) : (promote k w).scalars = w.scalars := by
  unfold promote
  split <;> rfl

theorem promoted_dim (k : ℕ) (w : Draw) :
    (promote k w).dim = if w.dim = k then 2*w.dim else w.dim := by
  unfold promote
  split <;> first | rfl | exact copies_dim w

theorem promoted_read (k : ℕ) (w : Draw) (i : Query) : (promote k w).read i = w.read i := by
  unfold promote
  split <;> first | rfl | exact copies_read w i

end FlagResolution.Window
