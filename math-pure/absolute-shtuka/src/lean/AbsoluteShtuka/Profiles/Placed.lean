module

public import AbsoluteShtuka.Profiles.WindowMap

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Profiles.Window
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.ClosedSubmoduleSystem Filter Topology
open scoped ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
variable {T : ClosedSubmoduleSystem} {p : Nat.Primes} (w : Window T p) {i j : Type} [Fintype i] [Fintype j]

def placed (F : Sublattice (T.Sub i)) (c : F ≤ T.C i) : Sublattice (w.D.toSubmoduleSystem.Sub i) where
  carrier := {X | ∃ Y ∈ F, w.app Y = X}
  supClosed' := by
    rintro _ ⟨X,x,rfl⟩ _ ⟨Y,y,rfl⟩
    exact ⟨_, F.sup_mem x y,w.join (c x) (c y)⟩
  infClosed' := by
    rintro _ ⟨X,x,rfl⟩ _ ⟨Y,y,rfl⟩
    exact ⟨_, F.inf_mem x y,w.meet (c x) (c y)⟩

abbrev latt (i : Type) [Fintype i] := w.placed (T.L i) (T.L_le_C i)
abbrev cls (i : Type) [Fintype i] := w.placed (T.C i) le_rfl

theorem lc {X : T.Sub i} (h : X ∈ T.L i) : X ∈ T.C i := T.L_le_C i h
theorem oc (T : ClosedSubmoduleSystem) : T.o ∈ T.C Unit := by
  simpa only [Sub.n_identity] using (h_ss_identity_mem (T:=T) (ι:=Unit))

theorem unit (i : Type) [Fintype i] : w.app (T.o.pow i) = (w.app T.o).pow i :=
  w.power _ (oc _) _

theorem basis (i : Type) [Fintype i] : (w.app T.o).pow i ∈ w.latt i :=
  ⟨_,T.pow_mem i,w.unit i⟩

theorem closed_image {M N : Space} (L : Sublattice (M.toSubmoduleSystem.Sub i))
    (f : M.toSubmoduleSystem.Sub i → N.toSubmoduleSystem.Sub i)
    (iso : ∀ X ∈ L, ∀ Y ∈ L, N.rel (f X) (f Y) = M.rel X Y)
    (c : ∀ (X : ℕ → M.toSubmoduleSystem.Sub i) Y, (∀ n, X n ∈ L) →
      Tendsto (fun n => M.rel (X n) Y + M.rel Y (X n)) atTop (𝓝 0) → Y ∈ L)
    (X : ℕ → N.toSubmoduleSystem.Sub i) Y (m : ∀ n, ∃ Z ∈ L, f Z = X n)
    (l : Tendsto (fun n => N.rel (X n) Y + N.rel Y (X n)) atTop (𝓝 0)) :
    ∃ Z ∈ L, f Z = Y := by
  have h : IsClosed (L : Set (M.toSubmoduleSystem.Sub i)) :=
    IsSeqClosed.isClosed fun a b ha t => c a b ha (EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mp t)
  let F : ↥L → N.toSubmoduleSystem.Sub i := fun Z => f Z.1
  have e : Isometry F := by
    intro Z W
    change edist (f Z.val) (f W.val) = edist Z.val W.val
    rw [EMetricSpaceEqOfEdistEqZeroTheory.edist_eq_rel,EMetricSpaceEqOfEdistEqZeroTheory.edist_eq_rel,iso _ Z.2 _ W.2,iso _ W.2 _ Z.2]
  have := h.completeSpace_coe
  have mm (n) : X n ∈ Set.range F := by
    obtain ⟨Z,z,k⟩ := m n
    exact ⟨⟨Z,z⟩,k⟩
  obtain ⟨Z,a⟩ := e.isClosedEmbedding.isClosed_range.mem_of_tendsto
    (EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mpr l) (Eventually.of_forall mm)
  exact ⟨Z.1,Z.2,a⟩

theorem closed (X : ℕ → w.D.toSubmoduleSystem.Sub i) Y (m : ∀ n, X n ∈ w.latt i)
    (l : Tendsto (fun n => w.D.rel (X n) Y + w.D.rel Y (X n)) atTop (𝓝 0)) :
    Y ∈ w.latt i :=
  closed_image (M:=T.toCompleteMeasuredSubmoduleSystem) (N:=w.D) (T.L i) w.app
    (fun _ x _ y => w.index (lc x) (lc y)) T.closed X Y m l

open Classical in
def back (X : w.D.toSubmoduleSystem.Sub i) : T.Sub i :=
  if h : ∃ Y ∈ T.C i, w.app Y = X then h.choose else ⊥

theorem recover {X : T.Sub i} (x : X ∈ T.C i) : w.back (w.app X) = X := by
  have h : ∃ Y ∈ T.C i, w.app Y = w.app X := ⟨_,x,rfl⟩
  rw [back,dite_eq_left h]
  exact w.faithful h.choose_spec.1 x h.choose_spec.2

def scale (s : ℝ) (X : w.D.toSubmoduleSystem.Sub i) := w.app (T.scale s (w.back X))

theorem at_scale (s : ℝ) {X : T.Sub i} (x : X ∈ T.C i) :
    w.scale s (w.app X) = w.app (T.scale s X) := by rw [scale,w.recover x]

theorem at_base (s : ℝ) (i : Type) [Fintype i] :
    w.scale s ((w.app T.o).pow i) = w.app (T.scale s (T.o.pow i)) := by
  rw [← w.unit,w.at_scale s h_ss_identity_mem]

theorem split [DecidableEq j] {t : Matrix j i ℤ} {s : Matrix i j ℤ}
    (h : t*s = 1) {X : T.Sub i} (x : X ∈ T.C i) :
    w.app (X.comap s) = (w.app X).comap s := by
  have incl {M : SubmoduleSystem.{0} ℤ} (Y : M.Sub i) : Y.comap s ≤ Y.map t := by
    have k := Sub.mono_identity t ((Sub.galois_connection_sub_order_on_submodules s).l_u_le Y)
    rwa [Sub.h_identity,h,Sub.matrix_eq_s] at k
  have g := w.pull s (T.map_mem_C t X x) x
  rw [inf_eq_right.mpr (incl X),w.image t x,inf_eq_right.mpr (incl _)] at g
  exact g

#print axioms closed
#print axioms recover
#print axioms split
end AbsoluteShtuka.Profiles.Window
