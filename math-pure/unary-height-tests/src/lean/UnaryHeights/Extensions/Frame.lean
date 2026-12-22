module

public import UnaryHeights.Extensions.Cofinal

@[expose] public section

noncomputable section
namespace LocalExtensions
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1400000
structure Frame (T : ArithmeticProofFramework.ClosedSubmoduleSystem) (N : CompleteMeasuredSubmoduleSystem.{0} ℤ) where
  j : ∀ {i : Type} [Fintype i], T.Sub i → N.Sub i
  zero : ∀ i [Fintype i], j (⊥ : T.Sub i) = ⊥
  add : ∀ {i} [Fintype i] {X Y : T.Sub i}, X ∈ T.C i → Y ∈ T.C i → j (X ⊔ Y) = j X ⊔ j Y
  image : ∀ {i k} [Fintype i] [Fintype k] (t : Matrix k i ℤ) {X : T.Sub i},
    X ∈ T.C i → j (X.map t) = (j X).map t
  pull : ∀ {i k} [Fintype i] [Fintype k] (t : Matrix k i ℤ) {X : T.Sub i} {Y : T.Sub k},
    X ∈ T.C i → Y ∈ T.C k → j (X ⊓ Y.comap t) = j X ⊓ (j Y).comap t
  rel : ∀ {i} [Fintype i] {X Y : T.Sub i}, X ∈ T.C i → Y ∈ T.C i → N.rel (j X) (j Y) = T.rel X Y

namespace Frame
variable {T : ArithmeticProofFramework.ClosedSubmoduleSystem} {N : CompleteMeasuredSubmoduleSystem.{0} ℤ} (f : Frame T N)
  {i k : Type} [Fintype i] [Fintype k] {X Y : T.Sub i}

theorem ord (hx : X ∈ T.C i) (hy : Y ∈ T.C i) : f.j X ≤ f.j Y ↔ X ≤ Y :=
  ⟨fun l => T.strict ((f.rel hx hy).symm.trans (N.rel_eq_zero_of_le l)),
   fun l => N.strict ((f.rel hx hy).trans (T.rel_eq_zero_of_le l))⟩

theorem inj (hx : X ∈ T.C i) (hy : Y ∈ T.C i) (e : f.j X = f.j Y) : X = Y :=
  le_antisymm ((f.ord hx hy).mp e.le) ((f.ord hy hx).mp e.ge)

theorem meet (hx : X ∈ T.C i) (hy : Y ∈ T.C i) : f.j (X ⊓ Y) = f.j X ⊓ f.j Y := by
  classical
  simpa only [comap_one] using f.pull 1 hx hy

theorem direct {Z : T.Sub k} (hx : X ∈ T.C i) (hz : Z ∈ T.C k) :
    f.j (X.directSum Z) = (f.j X).directSum (f.j Z) := by
  classical
  rw [DepCondition.direct_sum_submodules_eq_matrix,DepCondition.direct_sum_submodules_eq_matrix,
    f.add (T.map_mem_C _ _ hx) (T.map_mem_C _ _ hz),f.image _ hx,f.image _ hz]

theorem restrict_eq {M : SubmoduleSystem.{0} ℤ} [DecidableEq k] (t : Matrix k i ℤ)
    (s : Matrix i k ℤ) (e : t * s = 1) (Z : M.Sub i) :
    Z.map t ⊓ Z.comap s = Z.comap s := by
  apply inf_eq_right.mpr
  have h := mono_identity t (comap_submodule_le_b s Z)
  rwa [h_identity,e,matrix_eq_s] at h

theorem split [DecidableEq k] (t : Matrix k i ℤ) (s : Matrix i k ℤ) (e : t * s = 1)
    (hx : X ∈ T.C i) : f.j (X.comap s) = (f.j X).comap s := by
  have h := f.pull s (T.map_mem_C t X hx) hx
  rwa [restrict_eq t s e,f.image t hx,restrict_eq t s e] at h

theorem power (i : Type) [Fintype i] {S : T.Sub Unit} (hs : S ∈ T.C Unit) :
    f.j (S.pow i) = (f.j S).pow i := by
  classical
  rw [DepCondition.univ_identity_range_gt_rel,DepCondition.univ_identity_range_gt_rel]
  let u := fun j : i => (matrixKroneckerMatrices ℤ fun _ : Unit => j).transpose
  suffices ∀ s : Finset i, s.sup (fun j => S.map (u j)) ∈ T.C i ∧
      f.j (s.sup fun j => S.map (u j)) = s.sup fun j => (f.j S).map (u j) from (this _).2
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty] using And.intro (T.bot_mem' i) (f.zero i)
  | insert a s h ih =>
    have m := T.map_mem_C (u a) S hs
    rw [Finset.sup_insert,Finset.sup_insert]
    exact ⟨(T.C i).sup_mem m ih.1,(f.add m ih.1).trans (congrArg₂ (· ⊔ ·) (f.image _ hs) ih.2)⟩

end Frame
end LocalExtensions
