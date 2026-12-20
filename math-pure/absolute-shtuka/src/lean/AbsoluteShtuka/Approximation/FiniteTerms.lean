module

public import AbsoluteShtuka.Approximation.CountCuts

@[expose] public section

/- Enumerate terms over a countable field up to changes of finite coordinate names. -/
noncomputable section
namespace AbsoluteShtuka.Approximation
open ArithmeticProofFramework MapRelIffMapInfTheory SubmoduleSystem SubmoduleSystem.Sub ArithmeticProofFramework.RealValuedLattice
set_option maxHeartbeats 2000000
variable {K : Type} [Field K]
local instance [Countable K] {i j : Type} [Fintype i] [Fintype j] : Countable (Matrix i j K) :=
  inferInstanceAs (Countable (i → j → K))

variable {M : SubmoduleSystem.{0} K} {D : ℕ → Type} [∀ n, Fintype (D n)]
variable (C : ∀ n, Set (M.Sub (D n)))

inductive Term : ∀ (i : Type) [Fintype i], M.Sub i → Prop where
  | gen (n) {U} : U ∈ C n → Term (D n) U
  | bot (i) [Fintype i] : Term i ⊥
  | inf {i} [Fintype i] {A B} : Term i A → Term i B → Term i (A ⊓ B)
  | sup {i} [Fintype i] {A B} : Term i A → Term i B → Term i (A ⊔ B)
  | map {i j} [Fintype i] [Fintype j] (t : Matrix j i K) {A} : Term i A → Term j (Sub.map t A)
  | comap {i j} [Fintype i] [Fintype j] (t : Matrix j i K) {B} : Term j B → Term i (Sub.comap t B)


def stage : ℕ → (i : Type) → [Fintype i] → Set (M.Sub i)
  | 0, i, _ => {⊥} ∪ ⋃ k, ⋃ t : Matrix i (D k) K, (fun u : M.Sub (D k) => u.map t) '' (C k)
  | n+1, i, _ =>
    stage n i ∪ (Set.image2 (· ⊓ ·) (stage n i) (stage n i) ∪
    (Set.image2 (· ⊔ ·) (stage n i) (stage n i) ∪
    ((⋃ k : ℕ, ⋃ t : Matrix i (Fin k) K, (fun u : M.Sub (Fin k) => u.map t) '' stage n (Fin k)) ∪
     (⋃ k : ℕ, ⋃ t : Matrix (Fin k) i K, (fun u : M.Sub (Fin k) => u.comap t) '' stage n (Fin k)))))

theorem stage_count [Countable K] (h : ∀ n, (C n).Countable) (n : ℕ) (i : Type) [Fintype i] : (stage C n i).Countable := by
  induction n generalizing i with
  | zero =>
    rw [stage]
    exact (Set.countable_singleton _).union (Set.countable_iUnion fun k => Set.countable_iUnion fun _ => (h k).image _)
  | succ n ih =>
    rw [stage]
    exact (ih i).union (((ih i).image2 (ih i) _).union (((ih i).image2 (ih i) _).union
      ((Set.countable_iUnion fun k => Set.countable_iUnion fun _ => (ih (Fin k)).image _).union
        (Set.countable_iUnion fun k => Set.countable_iUnion fun _ => (ih (Fin k)).image _))))

theorem stage_inc (i : Type) [Fintype i] : Monotone (fun n => stage C n i) := by
  apply monotone_nat_of_le_succ
  intro n
  change stage C n i ⊆ stage C (n+1) i
  rw [stage]
  exact Set.subset_union_left

variable {C} {i : Type} [Fintype i]
theorem rename_code {A : M.Sub i} (h : Term C i A) :
    ∀ (j : Type) [Fintype j] (e : i ≃ j), ∃ n, supportEqAlgebraMap e A ∈ stage C n j := by
  induction h with
  | @gen n U hu =>
    intro j _ e
    refine ⟨0,?_⟩
    rw [stage]
    exact Or.inr (Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨selImpl K e.symm,U,hu,(comap_submodule_eq_sel e U).symm⟩⟩)
  | bot i =>
    intro j _ e
    refine ⟨0,?_⟩
    rw [stage,map_bot]
    exact Or.inl rfl
  | inf _ _ ha hb =>
    intro j _ e
    obtain ⟨n, hn⟩ := ha _ e
    obtain ⟨m, hm⟩ := hb _ e
    refine ⟨max n m + 1,?_⟩
    rw [stage,map_inf]
    exact Or.inr (Or.inl ⟨_,stage_inc C j (le_max_left n m) hn,
      _,stage_inc C j (le_max_right n m) hm,rfl⟩)
  | sup _ _ ha hb =>
    intro j _ e
    obtain ⟨n, hn⟩ := ha _ e
    obtain ⟨m, hm⟩ := hb _ e
    refine ⟨max n m + 1,?_⟩
    rw [stage,map_sup]
    exact Or.inr (Or.inr (Or.inl ⟨_,stage_inc C j (le_max_left n m) hn,
      _,stage_inc C j (le_max_right n m) hm,rfl⟩))
  | @map i j _ _ t A _ ih =>
    intro k _ e
    let d := Fintype.equivFin i
    obtain ⟨n,hn⟩ := ih _ d
    refine ⟨n+1,?_⟩
    rw [stage]
    refine Or.inr (Or.inr (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨Fintype.card i,
      Set.mem_iUnion.mpr ⟨selImpl K e.symm * (t * selImpl K d),_,hn,?_⟩⟩))))
    have c : (supportEqAlgebraMap d A).map (selImpl K d) = A :=
      (comap_submodule_eq_sel d.symm (supportEqAlgebraMap d A)).symm.trans (comap_submodule_eq_a_sub_order_iso d A)
    dsimp only
    rw [← h_identity,← h_identity,c]
    exact (comap_submodule_eq_sel e _).symm
  | @comap i j _ _ t B _ ih =>
    intro k _ e
    let d := Fintype.equivFin j
    obtain ⟨n,hn⟩ := ih _ d
    refine ⟨n+1,?_⟩
    rw [stage]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨Fintype.card j,
      Set.mem_iUnion.mpr ⟨(selImpl K d.symm * t) * selImpl K e,_,hn,?_⟩⟩))))
    have c : (supportEqAlgebraMap d B).comap (selImpl K d.symm) = B := comap_submodule_eq_a_sub_order_iso d B
    dsimp only
    rw [← comap_eq_v,← comap_eq_v,c]
    rfl

theorem term_covered {A : M.Sub i} (h : Term C i A) : A ∈ ⋃ n, stage C n i := by
  obtain ⟨n,hn⟩ := rename_code h i (Equiv.refl i)
  have c : supportEqAlgebraMap (Equiv.refl i) A = A := by
    apply SubmoduleSystem.Sub.ext
    intro x
    exact iff_sub_finite_mass_systems
  rw [c] at hn
  exact Set.mem_iUnion.mpr ⟨n,hn⟩

theorem dense_terms (O : ArithmeticGaussianGeometry) (j : Type) [Fintype j] :
    ∃ s : Set (O.M.Sub j), s.Countable ∧ ∀ U, U ∈ rankClosure s := by
  obtain ⟨C,hC,g⟩ := count_generators O
  let S : ∀ _ : ℕ, Set (O.M.Sub Unit) := fun _ => C
  refine ⟨⋃ n, stage (D:=fun _ => Unit) S n j,Set.countable_iUnion
    (fun n => stage_count (D:=fun _ => Unit) S (fun _ => hC) n j),?_⟩
  intro U ε hε
  obtain ⟨B,hb,d⟩ := g j U ε hε
  refine ⟨B,term_covered ?_,d⟩
  clear d U
  induction hb with
  | gen u => exact .gen 0 u
  | bot i => exact .bot i
  | inf _ _ a b => exact .inf a b
  | sup _ _ a b => exact .sup a b
  | map t _ a => exact .map t a
  | comap t _ a => exact .comap t a

#print axioms stage_count
#print axioms stage_inc
#print axioms rename_code
#print axioms term_covered
#print axioms dense_terms
end AbsoluteShtuka.Approximation
