module

public import UnaryHeights.Comparison.Arity

@[expose] public section

noncomputable section
namespace RankComparison
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.RealValuedLattice
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric
variable {A B : ArithmeticGaussianGeometry} {i j : Type} [Fintype i] [Fintype j]

abbrev Arrow (A B : ArithmeticGaussianGeometry) := A.M.toSubmoduleSystem.Hom B.M.toSubmoduleSystem
def Marked (A B : ArithmeticGaussianGeometry) (f : Arrow A B) := ∀ a, f.app Unit (cuts A a) = cuts B a

theorem on_terms {f : Arrow A B} (m : Marked A B f) (e : Form i) :
    f.app i (ev A e) = ev B e := by
  induction e with
  | gen a => exact m a
  | bot i => exact f.app_eq_bot
  | inf _ _ h k => exact (f.app_identity _ _).trans (congrArg₂ (· ⊓ ·) h k)
  | sup _ _ h k => exact (f.app_sup _ _).trans (congrArg₂ (· ⊔ ·) h k)
  | map t _ h => exact (f.app_map _ _).trans (congrArg (Sub.map t) h)
  | comap t _ h => exact (f.app_comap _ _).trans (congrArg (Sub.comap t) h)

theorem extend (h : Profiles A B) (i : Type) [Fintype i] :
    ∃! f : A.M.Sub i → B.M.Sub i, Isometry f ∧ Function.Surjective f ∧
      ∀ e : Form i, f (ev A e) = ev B e := by
  refine GaussianModel.reconstruct _ _ (dense A i) (dense B i) ?_
  intro e d
  exact congrArg₂ (· - ·) (h (e.sup d)).symm (h (e.inf d)).symm

def cmp (h : Profiles A B) (i : Type) [Fintype i] := (extend h i).exists.choose
theorem cmp_ev (h : Profiles A B) (e : Form i) : cmp h i (ev A e) = ev B e :=
  (extend h i).exists.choose_spec.2.2 e
theorem cmp_iso (h : Profiles A B) (i : Type) [Fintype i] : Isometry (cmp h i) :=
  (extend h i).exists.choose_spec.1
theorem cmp_sur (h : Profiles A B) (i : Type) [Fintype i] : Function.Surjective (cmp h i) :=
  (extend h i).exists.choose_spec.2.1
theorem cmp_order (h : Profiles A B) (U V : A.M.Sub i) : cmp h i U ≤ cmp h i V ↔ U ≤ V :=
  GaussianModel.preserve_order (cmp_iso h i) (cmp_ev h (.bot i)) U V
def equiv (h : Profiles A B) (i : Type) [Fintype i] : A.M.Sub i ≃o B.M.Sub i :=
  ⟨Equiv.ofBijective _ ⟨(cmp_iso h i).injective,cmp_sur h i⟩,cmp_order h _ _⟩

theorem cmp_map (h : Profiles A B) (t : Matrix j i ℚ) (U : A.M.Sub i) :
    cmp h j (U.map t) = (cmp h i U).map t := by
  have cont (M : FiniteMassSubmoduleSystem.{0} ℚ) : Continuous (fun V : M.Sub i => V.map t) :=
    (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by
      rw [NNReal.coe_one,one_mul]; exact rank_distance_image_le (M := M) t x y)).continuous
  refine (dense A i).induction_on U (p := fun V => cmp h j (V.map t) = (cmp h i V).map t)
    (isClosed_eq ((cmp_iso h j).continuous.comp (cont _))
      ((cont _).comp (cmp_iso h i).continuous)) ?_
  intro e
  rw [cmp_ev]
  exact cmp_ev h (e.map t)

theorem cmp_pre (h : Profiles A B) (t : Matrix j i ℚ) (V : A.M.Sub j) :
    cmp h i (V.comap t) = (cmp h j V).comap t := by
  apply eq_of_forall_le_iff
  intro X
  obtain ⟨U,rfl⟩ := cmp_sur h i X
  rw [cmp_order, ← Sub.comap_submodule_iff, ← Sub.comap_submodule_iff, ← cmp_map, cmp_order]

def arrow (h : Profiles A B) : Arrow A B where
  app i _ :=
    let e := equiv h i
    { toFun := e, map_sup' := e.map_sup, map_inf' := e.map_inf
      map_top' := e.map_top, map_bot' := e.map_bot }
  app_map := cmp_map h
  app_comap := cmp_pre h

theorem marked (h : Profiles A B) : Marked A B (arrow h) := fun a => cmp_ev h (.gen a)
theorem numerical (h : Profiles A B) : SubAppCondition (M := A.M) (N := B.M) (arrow h) :=
  fun i _ => GaussianModel.preserve_dim (cmp_iso h i) (cmp_ev h (.bot i))

theorem act (h : Profiles A B) (g : renamingGroup MixedAlphabetIndex) (U : A.M.Sub i) :
    cmp h i ((A.act.hom g).app i U) = (B.act.hom g).app i (cmp h i U) := by
  have cont (C : ArithmeticGaussianGeometry) : Isometry ((C.act.hom g).app i) := by
    have a : SubAppCondition (M := C.M) (N := C.M) (C.act.hom g) := C.rank_act g
    exact Isometry.of_dist_eq fun X Y => a.rank_distance_app X Y
  refine (dense A i).induction_on U (p := fun V =>
      cmp h i ((A.act.hom g).app i V) = (B.act.hom g).app i (cmp h i V))
    (isClosed_eq ((cmp_iso h i).continuous.comp (cont A).continuous)
      ((cont B).continuous.comp (cmp_iso h i).continuous)) ?_
  intro e
  obtain ⟨u,hu⟩ := move g e
  rw [← hu A,cmp_ev,cmp_ev,hu]

theorem reflects (h : Profiles A B) (u : ℕ → Form Unit) : Covers A u ↔ Covers B u := by
  unfold Covers
  rw [← (equiv h Unit).injective.eq_iff, OrderIso.map_iSup, OrderIso.map_top]
  simp only [show ∀ v : Form Unit, equiv h Unit (ev A v) = ev B v from cmp_ev h]

theorem collapse : Refines A B ↔ Profiles A B :=
  ⟨profile,fun h u => (reflects h u).mp⟩

end RankComparison
