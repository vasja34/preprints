module

public import AbsoluteShtuka.Realization.Full

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Realization
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem AbsoluteShtuka.Realization.Stream
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric

variable {p : Nat.Primes} {ι κ : Type} [Fintype ι] [Fintype κ]

def ordered (p : Nat.Primes) (ι : Type) [Fintype ι] : Subspace p ι ≃o Subspace p ι :=
  ⟨frobeniusPermutation p ι,full_order _ _⟩

theorem orbit_eq (x : C canon p ι) (n : ℤ) :
    (ordered p ι ^ n) (realize x) = realize ((phi canon_rank p ι ^ n) x) := by
  have step (j : ℤ) :
      ((ordered p ι ^ (j+1)) (realize x) = realize ((phi canon_rank p ι ^ (j+1)) x)) ↔
      ((ordered p ι ^ j) (realize x) = realize ((phi canon_rank p ι ^ j) x)) := by
    rw [add_comm j, zpow_add, zpow_add, zpow_one, zpow_one, Equiv.Perm.mul_apply,← eval_frobenius]
    exact (frobeniusPermutation p ι).injective.eq_iff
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
  obtain ⟨x,rfl⟩ := whole U
  rw [← image_actual, orbit_eq, orbit_eq, all_powers, image_actual]

theorem orbit_pre (n : ℤ) (t : Matrix κ ι (AlgebraicClosureZMod p)) (V : Subspace p κ) :
    (ordered p ι ^ n) (V.comap t) =
      ((ordered p κ ^ n) V).comap (t.map (sigma p ^ n : AlgebraicClosureZMod p ≃+* AlgebraicClosureZMod p)) := by
  apply eq_of_forall_le_iff
  intro U
  obtain ⟨X,rfl⟩ := (ordered p ι ^ n).surjective U
  rw [OrderIso.le_iff_le, ← Sub.comap_submodule_iff, ← Sub.comap_submodule_iff,← orbit_mat, OrderIso.le_iff_le]

theorem lift_rows (U : Subspace p ι) :
    liftSubspace U = rows (sigma p) (fun n => ((ordered p ι ^ n) U).val) := by
  obtain ⟨x,rfl⟩ := whole U
  rw [eval_lift]
  simp_rw [orbit_eq]
  rfl

theorem lift_bot : liftSubspace (⊥ : Subspace p ι) = ⊥ := by
  rw [lift_rows]
  simp only [map_bot,Sub.coe_bot]
  apply bot_unique
  intro z hz
  have h (n : ℤ) : (fun i => atTime (z i) n) = (0 : ι → (canon.res p).M.W) := hz n
  change z = 0
  exact (funext fun i => funext fun n => congrFun (h n) i)

theorem lift_inf (U V : Subspace p ι) : liftSubspace (U ⊓ V) = liftSubspace U ⊓ liftSubspace V := by
  rw [lift_rows,lift_rows,lift_rows]
  simp only [map_inf,Sub.sub_matrix_eq]
  apply Submodule.ext
  intro z
  exact forall_and

theorem lift_sup (U V : Subspace p ι) : liftSubspace (U ⊔ V) = liftSubspace U ⊔ liftSubspace V := by
  rw [lift_rows,lift_rows,lift_rows,row_sum]
  simp only [map_sup,Sub.coe_sup_subspace]

theorem lift_preimage (t : Matrix κ ι (AlgebraicClosureZMod p)) (V : Subspace p κ) :
    liftSubspace (V.comap t) = (liftSubspace V).comap (arithmeticAction (Space canon p) t) := by
  rw [lift_rows,lift_rows]
  unfold Space
  rw [row_pre]
  simp_rw [orbit_pre]
  rfl

def admissibleSubspaces (p : Nat.Primes) (ι : Type) : Set (Submodule (AlgebraicClosureZMod p) (ι → Space canon p)) :=
  {X | ∃ (_ : Fintype ι) (U : Subspace p ι), liftSubspace U = X}

theorem express {X : Submodule (AlgebraicClosureZMod p) (ι → Space canon p)} (h : X ∈ admissibleSubspaces p ι) :
    ∃ U : Subspace p ι, liftSubspace U = X := by
  rename_i ft
  obtain ⟨e,U,a⟩ := h
  have := Subsingleton.elim e ft
  subst e
  exact ⟨U,a⟩

def raw (p : Nat.Primes) : SubmoduleSystem.{0} (AlgebraicClosureZMod p) where
  W := Space canon p
  D := admissibleSubspaces p
  bot_mem _ _ := ⟨inferInstance, ⊥, lift_bot⟩
  inf_mem := by
    intro i _ X Y hx hy
    obtain ⟨U,rfl⟩ := express hx
    obtain ⟨V,rfl⟩ := express hy
    exact ⟨inferInstance, U ⊓ V, lift_inf U V⟩
  sup_mem := by
    intro i _ X Y hx hy
    obtain ⟨U,rfl⟩ := express hx
    obtain ⟨V,rfl⟩ := express hy
    exact ⟨inferInstance, U ⊔ V, lift_sup U V⟩
  map_mem := by
    intro i j _ _ t X hx
    obtain ⟨U,rfl⟩ := express hx
    exact ⟨inferInstance, U.map t, (full_image t U).symm⟩
  comap_mem := by
    intro i j _ _ t X hx
    obtain ⟨V,rfl⟩ := express hx
    exact ⟨inferInstance,V.comap t,lift_preimage t V⟩

def embed (U : Subspace p ι) : (raw p).Sub ι := ⟨liftSubspace U,inferInstance,U,rfl⟩

theorem cover (p : Nat.Primes) (ι : Type) [Fintype ι] : Function.Surjective (embed (p:=p) (ι:=ι)) := by
  intro X
  obtain ⟨U,h⟩ := express (p:=p) (ι:=ι) X.property
  exact ⟨U,Subtype.ext h⟩

def toRows (p : Nat.Primes) (ι : Type) [Fintype ι] : Subspace p ι ≃o (raw p).Sub ι where
  toEquiv := Equiv.ofBijective embed
    ⟨fun _ _ e => full_inj _ _ (congrArg Subtype.val e),cover p ι⟩
  map_rel_iff' := by
    intro U V
    change liftSubspace U ≤ liftSubspace V ↔ U ≤ V
    rw [← inf_eq_left,← lift_inf, (full_inj _ _).eq_iff,inf_eq_left]

#print axioms orbit_eq
#print axioms orbit_pre
#print axioms lift_rows
#print axioms lift_preimage
#print axioms raw
#print axioms cover
#print axioms toRows
end AbsoluteShtuka.Realization
