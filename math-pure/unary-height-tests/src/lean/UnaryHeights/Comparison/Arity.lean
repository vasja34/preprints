module

public import UnaryHeights.Comparison.Cover
public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.HSInf

@[expose] public section

noncomputable section
namespace RankComparison
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.FiniteMassSubmoduleSystem
variable {i j : Type} [Fintype i] [Fintype j] {A B : ArithmeticGaussianGeometry}

theorem split (C : ArithmeticGaussianGeometry) (t : Matrix j i ℚ) (e : Form i) :
    num C e = num C (e.map t) + num C (e.inf ((SubmoduleEval.bot j).comap t)) :=
  rank_eq_rank_map_add_rank_inf_ker (M := C.M) t (ev C e)

theorem flag (h : Refines A B) (s : Finset i) (e : Form i)
    (z : ∀ x ∈ (ev A e).1, ∀ k, k ∉ s → x k = 0) : num A e ≤ num B e := by
  classical
  induction s using Finset.induction_on generalizing e with
  | empty =>
    have q : ev A e = ⊥ := bot_unique fun x hx => sub_iff_s_identity.mpr <|
      funext fun k => z x hx k (Finset.notMem_empty k)
    unfold num
    rw [q,FiniteMassSubmoduleSystem.rank_bot]
    exact ENNReal.toReal_nonneg
  | @insert k s _ ih =>
    let t := selImpl ℚ (fun _ : Unit => k)
    rw [split A t e,split B t e]
    refine add_le_add (unary_le A B h _) (ih _ ?_)
    intro x hx r hr
    change x ∈ (ev A e ⊓ Sub.comap t ⊥ : A.M.Sub i).1 at hx
    rw [sub_matrix_eq, Submodule.mem_inf] at hx
    by_cases q : r = k
    · subst r
      exact congrFun (sub_iff_s_identity.mp (comap_submodule_iff_order_on_submodules.mp hx.2)) ()
    · exact z x hx.1 r (by simp [q,hr])

theorem all_le (h : Refines A B) (e : Form i) : num A e ≤ num B e :=
  flag h Finset.univ e (fun _ _ k hk => (hk (Finset.mem_univ k)).elim)

def full (i : Type) [Fintype i] : Form i := (SubmoduleEval.bot i).comap (0 : Matrix i i ℚ)
theorem full_ev (C : ArithmeticGaussianGeometry) : ev C (full i) = ⊤ := Sub.comap_submodule_eq_top _

theorem pre (C : ArithmeticGaussianGeometry) (t : Matrix j i ℚ) (e : Form j) :
    num C (e.comap t) + num C (((full i).map t).sup e) = Fintype.card i + num C e := by
  change FiniteMassSubmoduleSystem.rank (M := C.M) (Sub.comap t (ev C e)) +
    FiniteMassSubmoduleSystem.rank (M := C.M) ((ev C (full i)).map t ⊔ ev C e) = _ + FiniteMassSubmoduleSystem.rank (M := C.M) (ev C e)
  rw [full_ev,comap_submodule_eq_sub_hs_inf,rank_top_eq_card_mul_mass,C.mass]
  linarith [rank_sup_add_rank_inf (M := C.M) ((⊤ : C.M.Sub i).map t) (ev C e)]

def Profiles (A B : ArithmeticGaussianGeometry) := ∀ {i : Type} [Fintype i] (e : Form i), num A e = num B e
theorem squeeze_profile (h0 : ∀ {j : Type} [Fintype j] (v : Form j), num A v ≤ num B v) : Profiles A B := by
  intro i _ e
  induction e with
  | gen a =>
    exact (A.toGaussianGeometry.step_eq_norm a.1.property a.2).trans (B.toGaussianGeometry.step_eq_norm a.1.property a.2).symm
  | bot i => exact (FiniteMassSubmoduleSystem.rank_bot (M := A.M) (ι := i)).trans (FiniteMassSubmoduleSystem.rank_bot (M := B.M) (ι := i)).symm
  | inf x y p q | sup x y p q =>
    have m (C : ArithmeticGaussianGeometry) : num C (x.sup y) + num C (x.inf y) = num C x + num C y :=
      rank_sup_add_rank_inf (M := C.M) (ev C x) (ev C y)
    linarith [m A,m B,h0 (x.sup y),h0 (x.inf y)]
  | @map i j _ _ t x ih =>
    linarith [split A t x,split B t x,h0 (x.map t),h0 (x.inf ((SubmoduleEval.bot j).comap t))]
  | @comap i j _ _ t x ih =>
    linarith [pre A t x,pre B t x,h0 (x.comap t),h0 (((full i).map t).sup x)]

theorem profile (h : Refines A B) : Profiles A B := squeeze_profile (all_le h)
end RankComparison
