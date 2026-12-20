module

public import AbsoluteShtuka.Realization.Conclusion

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Realization
open AbsoluteShtuka.Ranks AbsoluteShtuka.Ranks.Hull AbsoluteShtuka.Ranks.Query ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric

variable (p : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem all_cuts (x : Path) (a : ℝ) :
    ((omegaPrime.res p).F x).step a = omegaPrime.red p ((omegaPrime.F x).step a) :=
  congrArg ((forward p).app Unit) (normalized_step p x a)

theorem core_dense : Dense (Core omegaPrime p ι) := by
  have incl : ∀ {i} [Fintype i] {U : Bundle p i}, Made omegaPrime p U → U ∈ Core omegaPrime p i := by
    have s := AbsoluteShtuka.Realization.stable (A:=omegaPrime) (p:=p)
    intro i _ U h
    induction h with
    | red S => exact ⟨label _ _ S,label_value S⟩
    | step x a =>
      rw [all_cuts]
      exact ⟨label _ _ _,label_value _⟩
    | zero i => exact s.bot i
    | meet _ _ i j => exact s.inf i j
    | join _ _ i j => exact s.sup i j
    | image t _ i => exact s.map t i
    | pre t _ i => exact s.comap t i
    | move g _ i => exact moves g i
  intro X
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨Y,h,d⟩ := AbsoluteShtuka.Realization.generated p ι X ε he
  exact ⟨Y,incl h,d⟩

theorem agree {f g : Bundle p ι → Bundle p ι} (a : Isometry f) (b : Isometry g)
    (e : ∀ q : Query omegaPrime p ι, f q.value = g q.value) : f = g := by
  funext X
  have incl : Core omegaPrime p ι ⊆ {x | f x = g x} := by
    rintro _ ⟨q,rfl⟩
    exact e q
  exact closure_minimal incl (isClosed_eq a.continuous b.continuous) (core_dense p X)

def Obeys (g : ∀ (i : Type) [Fintype i], Bundle p i ≃o Bundle p i) : Prop :=
  ∀ (i j : Type) [Fintype i] [Fintype j] (t : Matrix j i (AlgebraicClosureZMod p)) (U : Bundle p i),
    g j (U.map t) = (g i U).map (t.map (sigma p))

variable {p}
theorem pre_rule {g : ∀ i [Fintype i], Bundle p i ≃o Bundle p i} (h : Obeys p g)
    (t : Matrix κ ι (AlgebraicClosureZMod p)) (V : Bundle p κ) :
    g ι (V.comap t) = (g κ V).comap (t.map (sigma p)) := by
  apply eq_of_forall_le_iff
  intro U
  obtain ⟨X,rfl⟩ := (g ι).surjective U
  rw [OrderIso.le_iff_le,← Sub.comap_submodule_iff,← Sub.comap_submodule_iff,← h,OrderIso.le_iff_le]

theorem formula {g : ∀ i [Fintype i], Bundle p i ≃o Bundle p i} (h : Obeys p g)
    (r : ∀ i [Fintype i] (S : omegaPrime.M.Sub i), g i (omegaPrime.red p S) = omegaPrime.red p S)
    (q : Query omegaPrime p ι) : g ι q.value = q.twist.value := by
  unfold value
  rw [h,map_inf,r,pre_rule h,map_bot]
  rfl

theorem uniquely_determined (g : ∀ i [Fintype i], Bundle p i ≃o Bundle p i)
    (e : ∀ i [Fintype i], Isometry (g i)) (h : Obeys p g)
    (r : ∀ i [Fintype i] (S : omegaPrime.M.Sub i), g i (omegaPrime.red p S) = omegaPrime.red p S) :
    ∀ i [Fintype i], g i = subspaceFrobenius p i := by
  intro i _
  apply OrderIso.ext
  exact agree p (e i) (Isometry.of_dist_eq (length p)) fun q =>
    (formula h r q).trans (formula (g:=subspaceFrobenius p) (fun _ _ _ _ => natural p)
      (fun _ _ => fixes_reductions p) q).symm

theorem commutes (p : Nat.Primes) (u : renamingGroup MixedAlphabetIndex) (X : Bundle p ι) :
    subspaceFrobenius p ι (((omegaPrime.res p).act.hom u).app ι X) =
      ((omegaPrime.res p).act.hom u).app ι (subspaceFrobenius p ι X) := by
  let T := (omegaPrime.res p).act.hom u
  have t : SubAppCondition (M:=(omegaPrime.res p).M) (N:=(omegaPrime.res p).M) T :=
    (omegaPrime.res p).rank_act u
  have i : Isometry (T.app ι) := Isometry.of_dist_eq fun _ _ => t.rank_distance_app _ _
  have k : Isometry (subspaceFrobenius p ι) := Isometry.of_dist_eq (length p)
  have eq (q : Query omegaPrime p ι) : T.app ι q.value =
      ({q with space := (omegaPrime.act.hom u).app _ q.space} : Query omegaPrime p ι).value := by
    dsimp only [value,T]
    rw [Hom.app_map,Hom.app_identity,Hom.app_comap,Hom.app_eq_bot,omegaPrime.red_act]
  have f (q : Query omegaPrime p ι) : subspaceFrobenius p ι q.value = q.twist.value :=
    formula (g:=subspaceFrobenius p) (fun _ _ _ _ => natural p) (fun _ _ => fixes_reductions p) q
  refine congrFun (agree p (k.comp i) (i.comp k) ?_) X
  intro q
  simp only [Function.comp_apply, eq, f]
  rfl

#print axioms all_cuts
#print axioms core_dense
#print axioms pre_rule
#print axioms uniquely_determined
#print axioms commutes
end AbsoluteShtuka.Realization

namespace AbsoluteShtuka.Realization
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem AbsoluteShtuka.Realization.Stream

theorem has_vector (p : Nat.Primes) : ∃ v : (canon.res p).M.W, v ≠ 0 := by
  by_contra! h
  have e : (⊤ : (canon.res p).M.Sub Unit) = ⊥ := by
    apply bot_unique
    intro x _
    exact funext fun i => h (x i)
  have m := (canon.res p).mass
  change rank (M:=(canon.res p).M) (⊤ : (canon.res p).M.Sub Unit) = 1 at m
  rw [e,FiniteMassSubmoduleSystem.rank_bot] at m
  exact zero_ne_one m

theorem iterate_shift (p : Nat.Primes) (x : Space canon p) (i : ℕ) (n : ℤ) :
    atTime ((operator canon p)^[i] x) n = atTime x (n + i) := by
  induction i generalizing n with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    change atTime ((operator canon p)^[j] x) (n+1) = _
    rw [ih]
    congr 1
    omega

theorem infinite_orbit (p : Nat.Primes) :
    ∃ x : (omegaPrime.res p).M.W,
      Function.Injective (fun i : ℕ => (operator canon p)^[i] x) := by
  obtain ⟨v,hv⟩ := has_vector p
  let x : Space canon p := fun n => if n = 0 then v else 0
  refine ⟨x,?_⟩
  intro i j h
  by_contra ne
  have b := congrArg (fun z : Space canon p => atTime z (-i)) h
  change atTime ((operator canon p)^[i] x) (-i) = atTime ((operator canon p)^[j] x) (-i) at b
  rw [iterate_shift,iterate_shift,neg_add_cancel] at b
  have s : -(i : ℤ) + j ≠ 0 := by omega
  exact hv (by simpa only [x,atTime,ite_true,ite_eq_right s] using b)

#print axioms has_vector
#print axioms iterate_shift
#print axioms infinite_orbit
end AbsoluteShtuka.Realization
