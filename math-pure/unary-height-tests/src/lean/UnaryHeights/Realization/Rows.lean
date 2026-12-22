module

-- Stream realization adapted from the authors’ earlier vector construction.
public import UnaryHeights.Realization.Stream

@[expose] public section

noncomputable section
namespace StreamModel
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem StreamModel.Stream
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric

variable {p : Nat.Primes} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev canon := IntegralRealization.build
abbrev canon_rank : RankConstruction.FixedRanks canon := GaussianModel.frobenius
abbrev canon_dense (p : Nat.Primes) : RankConstruction.Hull.Generated canon p := GaussianModel.generated p
abbrev Subspace (p : Nat.Primes) (ι : Type) := (canon.res p).M.Sub ι
abbrev ordered (p : Nat.Primes) (ι : Type) [Fintype ι] : Subspace p ι ≃o Subspace p ι :=
  GaussianModel.latticeFrob p ι
abbrev F (p : Nat.Primes) (ι : Type) [Fintype ι] := (ordered p ι).toEquiv

theorem full_fixed (p : Nat.Primes) (S : canon.M.Sub ι) :
    F p ι (canon.red p S) = canon.red p S := GaussianModel.phi_red S
theorem full_isometry (p : Nat.Primes) (ι : Type) [Fintype ι] :
    Isometry (F p ι) := GaussianModel.isometric p ι
theorem full_matrix (t : Matrix κ ι (AlgebraicClosureZMod p)) (U : Subspace p ι) :
    F p κ (U.map t) = (F p ι U).map (t.map (sigma p)) := GaussianModel.phi_map t U

def J (U : Subspace p ι) : Submodule (AlgebraicClosureZMod p) (ι → Space canon p) :=
  present (sigma p) (fun X : Subspace p ι => X.val) (F p ι) U
theorem full_inj (p : Nat.Primes) (ι : Type) [Fintype ι] :
    Function.Injective (J (p:=p) (ι:=ι)) :=
  faithful _ _ _ Subtype.val_injective

theorem full_vectors (U : Subspace p ι) (z : ι → Space canon p) :
    (fun i => operator canon p (z i)) ∈ J (F p ι U) ↔ z ∈ J U :=
  vector_action _ _ _ _ _

theorem powers (n : ℤ) (t : Matrix κ ι (AlgebraicClosureZMod p)) (x : Subspace p ι) :
    (F p κ ^ n) (x.map t) =
      ((F p ι ^ n) x).map (t.map (sigma p ^ n : AlgebraicClosureZMod p ≃+* AlgebraicClosureZMod p)) := by
  let s (i : ℤ) := t.map (sigma p ^ i : AlgebraicClosureZMod p ≃+* AlgebraicClosureZMod p)
  have step (i : ℤ) : s (i+1) = (s i).map (sigma p) := by
    unfold s
    rw [add_comm,zpow_add,zpow_one]
    rfl
  have zero : s 0 = t := by unfold s; rw [zpow_zero]; rfl
  have next (i : ℤ) :
      ((F p κ ^ (i+1)) (x.map t) = ((F p ι ^ (i+1)) x).map (s (i+1))) ↔
      ((F p κ ^ i) (x.map t) = ((F p ι ^ i) x).map (s i)) := by
    rw [step,add_comm i,zpow_add,zpow_add,zpow_one,zpow_one,
      Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,← full_matrix,Equiv.apply_eq_iff_eq]
  change _ = ((F p ι ^ n) x).map (s n)
  induction n using Int.induction_on with
  | zero => rw [zero,zpow_zero,zpow_zero,Equiv.Perm.one_apply,Equiv.Perm.one_apply]
  | succ i ih => exact (next i).mpr ih
  | pred i ih =>
    apply (next _).mp
    rw [sub_add_cancel]
    exact ih

theorem orbit_eq (n : ℤ) (U : Subspace p ι) :
    (ordered p ι ^ n) U = (F p ι ^ n) U := by
  have step (j : ℤ) :
      ((ordered p ι ^ (j+1)) U = (F p ι ^ (j+1)) U) ↔
      ((ordered p ι ^ j) U = (F p ι ^ j) U) := by
    rw [add_comm j,zpow_add,zpow_add,zpow_one,zpow_one,Equiv.Perm.mul_apply]
    exact (F p ι).injective.eq_iff
  induction n using Int.induction_on with
  | zero => rw [zpow_zero,zpow_zero]; rfl
  | succ j e => exact (step _).mpr e
  | pred j e =>
    apply (step _).mp
    rw [sub_add_cancel]
    exact e

theorem orbit_mat (n : ℤ) (t : Matrix κ ι (AlgebraicClosureZMod p)) (U : Subspace p ι) :
    (ordered p κ ^ n) (U.map t) =
      ((ordered p ι ^ n) U).map (t.map (sigma p ^ n : AlgebraicClosureZMod p ≃+* AlgebraicClosureZMod p)) := by
  rw [orbit_eq,orbit_eq,powers]

theorem orbit_pre (n : ℤ) (t : Matrix κ ι (AlgebraicClosureZMod p)) (V : Subspace p κ) :
    (ordered p ι ^ n) (V.comap t) =
      ((ordered p κ ^ n) V).comap (t.map (sigma p ^ n : AlgebraicClosureZMod p ≃+* AlgebraicClosureZMod p)) := by
  apply eq_of_forall_le_iff
  intro U
  obtain ⟨X,rfl⟩ := (ordered p ι ^ n).surjective U
  rw [OrderIso.le_iff_le, ← Sub.comap_submodule_iff, ← Sub.comap_submodule_iff,← orbit_mat, OrderIso.le_iff_le]

theorem j_rows (U : Subspace p ι) :
    J U = rows (sigma p) (fun n => ((ordered p ι ^ n) U).val) := by
  simp_rw [orbit_eq]
  rfl

theorem full_image (t : Matrix κ ι (AlgebraicClosureZMod p)) (U : Subspace p ι) :
    (J U).map (arithmeticAction (Space canon p) t) = J (U.map t) := by
  rw [j_rows,j_rows]
  unfold Space
  rw [row_image]
  simp_rw [orbit_mat]
  rfl

theorem j_bot : J (⊥ : Subspace p ι) = ⊥ := by
  rw [j_rows]
  simp only [map_bot,Sub.coe_bot]
  apply bot_unique
  intro z hz
  have h (n : ℤ) : (fun i => atTime (z i) n) = (0 : ι → (canon.res p).M.W) := hz n
  change z = 0
  exact (funext fun i => funext fun n => congrFun (h n) i)

theorem j_inf (U V : Subspace p ι) : J (U ⊓ V) = J U ⊓ J V := by
  rw [j_rows,j_rows,j_rows]
  simp only [map_inf,Sub.sub_matrix_eq]
  apply Submodule.ext
  intro z
  exact forall_and

theorem j_sup (U V : Subspace p ι) : J (U ⊔ V) = J U ⊔ J V := by
  rw [j_rows,j_rows,j_rows,row_sum]
  simp only [map_sup,Sub.coe_sup_subspace]

theorem j_pre (t : Matrix κ ι (AlgebraicClosureZMod p)) (V : Subspace p κ) :
    J (V.comap t) = (J V).comap (arithmeticAction (Space canon p) t) := by
  rw [j_rows,j_rows]
  unfold Space
  rw [row_pre]
  simp_rw [orbit_pre]
  rfl

def D (p : Nat.Primes) (ι : Type) : Set (Submodule (AlgebraicClosureZMod p) (ι → Space canon p)) :=
  {X | ∃ (_ : Fintype ι) (U : Subspace p ι), J U = X}

theorem express {X : Submodule (AlgebraicClosureZMod p) (ι → Space canon p)} (h : X ∈ D p ι) :
    ∃ U : Subspace p ι, J U = X := by
  rename_i ft
  obtain ⟨e,U,a⟩ := h
  have := Subsingleton.elim e ft
  subst e
  exact ⟨U,a⟩

def raw (p : Nat.Primes) : SubmoduleSystem.{0} (AlgebraicClosureZMod p) where
  W := Space canon p
  D := D p
  bot_mem _ _ := ⟨inferInstance, ⊥, j_bot⟩
  inf_mem := by
    intro i _ X Y hx hy
    obtain ⟨U,rfl⟩ := express hx
    obtain ⟨V,rfl⟩ := express hy
    exact ⟨inferInstance, U ⊓ V, j_inf U V⟩
  sup_mem := by
    intro i _ X Y hx hy
    obtain ⟨U,rfl⟩ := express hx
    obtain ⟨V,rfl⟩ := express hy
    exact ⟨inferInstance, U ⊔ V, j_sup U V⟩
  map_mem := by
    intro i j _ _ t X hx
    obtain ⟨U,rfl⟩ := express hx
    exact ⟨inferInstance, U.map t, (full_image t U).symm⟩
  comap_mem := by
    intro i j _ _ t X hx
    obtain ⟨V,rfl⟩ := express hx
    exact ⟨inferInstance,V.comap t,j_pre t V⟩

def embed (U : Subspace p ι) : (raw p).Sub ι := ⟨J U,inferInstance,U,rfl⟩

theorem cover (p : Nat.Primes) (ι : Type) [Fintype ι] : Function.Surjective (embed (p:=p) (ι:=ι)) := by
  intro X
  obtain ⟨U,h⟩ := express (p:=p) (ι:=ι) X.property
  exact ⟨U,Subtype.ext h⟩

def toRows (p : Nat.Primes) (ι : Type) [Fintype ι] : Subspace p ι ≃o (raw p).Sub ι where
  toEquiv := Equiv.ofBijective embed
    ⟨fun _ _ e => full_inj _ _ (congrArg Subtype.val e),cover p ι⟩
  map_rel_iff' := by
    intro U V
    change J U ≤ J V ↔ U ≤ V
    rw [← inf_eq_left,← j_inf, (full_inj _ _).eq_iff,inf_eq_left]

end StreamModel
