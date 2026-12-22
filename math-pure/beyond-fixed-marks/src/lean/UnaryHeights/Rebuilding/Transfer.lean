module

public import UnaryHeights.Rebuilding.Exact

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000
namespace Base
variable (b : Base) {i k m : Type} [Fintype i] [Fintype k] [Fintype m]

theorem uniform (a : Matrix k i ℤ) {S : b.T.Sub k} (s : S ∈ b.T.C k) :
    ∃ (P : b.T.Sub i) (u : Matrix i i ℤ), P ∈ b.T.C i ∧
      ∀ {N : CompleteMeasuredSubmoduleSystem.{0} ℤ} (f : Frame b.T N), Divided N.toSubmoduleSystem →
      (f.j S).comap a = f.j P ⊔ (⊤ : N.Sub i).map u := by
  obtain ⟨u,t,r⟩ := Divided.split a
  let E := S ⊓ (⊥ : b.T.Sub k).comap t
  have e : E ∈ b.T.C k := b.T.inf_comap_mem_C t _ s _ (b.T.bot_mem' _)
  have cut : ∀ {N : CompleteMeasuredSubmoduleSystem.{0} ℤ} (f : Frame b.T N), Divided N.toSubmoduleSystem →
      f.j E = f.j S ⊓ (⊤ : N.Sub i).map a := by
    intro N f h
    unfold E
    rw [f.pull t s (b.T.bot_mem' _),f.zero,(r h).2]
  have le : b.sect E ≤ (b.op a).range := by
    rw [← b.val e,cut b.frame (own b)]
    intro v hv
    have m : v ∈ ((⊤ : b.linear.Sub i).map a).val := hv.2
    obtain ⟨x,_,d⟩ := spec_iff_top.mp m
    exact ⟨x,d⟩
  obtain ⟨_,⟨P,p,rfl⟩,g⟩ := b.liftable a ⟨E,e,rfl⟩ le
  have pe := b.inj (b.T.map_mem_C a _ p) e ((b.image a p).trans g)
  refine ⟨P,u,p,?_⟩
  intro N f h
  have ra : (f.j P).map a = ((f.j S).comap a).map a := by
    rw [← f.image a p,pe,cut f h,comap_submodule_eq_sub,inf_comm]
  rw [← (r h).1,← algebra_map_eq_i,ra]
  exact le_antisymm (a_le_comap_submodule _ _) (monotone_setoid _ (comap_submodule_le_b _ _))

theorem escape {N : CompleteMeasuredSubmoduleSystem.{0} ℤ} (f : Frame b.T N)
    (a : Matrix k i ℤ) (nz : a ≠ 0) {S : b.T.Sub k} (s : S ∈ b.T.C k) :
    N.rel ((⊤ : N.Sub i).map a) (f.j S) = ∞ := by
  by_contra nh
  apply nz
  have x : b.Push (⊤ : b.SubU i) := b.form ⊤
  have y : b.Small (b.sect S) := ⟨_,s,rfl⟩
  apply b.no_escape (b.forward a x) y _ a
  · rintro _ ⟨z,rfl⟩
    exact ⟨z,trivial,rfl⟩
  rw [b.test_cost a x s]
  refine ne_top_of_le_ne_top nh (b.bound x (b.backward a (b.pure y)) ?_)
  intro D d _
  rw [b.image_test a d s,← f.rel (b.T.map_mem_C a _ d) s,f.image a d]
  exact N.rel_bound_enn_real (mono_identity _ le_top) _

theorem evaluate {N : CompleteMeasuredSubmoduleSystem.{0} ℤ} (f : Frame b.T N)
    (a : Matrix i i ℤ) (t : Matrix m i ℤ)
    {P : b.T.Sub i} (p : P ∈ b.T.C i) {S : b.T.Sub m} (s : S ∈ b.T.C m)
    [Decidable (t * a = 0)] :
    N.rel (f.j P ⊔ (⊤ : N.Sub i).map a) ((f.j S).comap t) =
    if t * a = 0 then b.T.rel (P.map t) S else ∞ := by
  rw [← N.toMeasuredSubmoduleSystem.rel_map_comap,sub_direct_sum_submodules,h_identity]
  split
  · rename_i e
    rw [e,matrix_eq_bot,sup_bot_eq,← f.image t p,f.rel (b.T.map_mem_C _ _ p) s]
  · rename_i nz
    exact top_unique ((b.escape f _ nz s).symm.le.trans (N.rel_bound_enn_real le_sup_right _))

theorem price {N : CompleteMeasuredSubmoduleSystem.{0} ℤ} (f : Frame b.T N) (h : Divided N.toSubmoduleSystem)
    (a : Matrix k i ℤ) (t : Matrix m i ℤ) {P : b.T.Sub k} (p : P ∈ b.T.C k)
    {S : b.T.Sub m} (s : S ∈ b.T.C m) :
    N.rel ((f.j P).comap a) ((f.j S).comap t) =
    b.space.rel ((b.frame.j P).comap a) ((b.frame.j S).comap t) := by
  classical
  obtain ⟨D,u,d,g⟩ := b.uniform a p
  rw [g f h, g b.frame (own b),b.evaluate f u t d s,b.evaluate b.frame u t d s]

end Base

end CoveredGeometry
