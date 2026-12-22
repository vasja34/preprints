module

public import UnaryHeights.Rebuilding.Extension

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000
namespace Base
variable (b : Base) {i k m : Type} [Fintype i] [Fintype k] [Fintype m]
variable {N : CompleteMeasuredSubmoduleSystem.{0} ℤ} (f : Frame b.T N) (h : Divided N.toSubmoduleSystem)

include h
theorem sends_map (t : Matrix k i ℤ) (X : b.space.Sub i) :
    b.send f (X.map t) = (b.send f X).map t := by
  obtain ⟨P,a,p,e,g⟩ := b.presentation f h X
  rw [← g,← e,sub_direct_sum_submodules,sub_direct_sum_submodules,h_identity,h_identity,← b.frame.image t p,← f.image t p]
  exact b.on_push f h _ (b.T.map_mem_C _ _ p)

theorem sends_sup (X Y : b.space.Sub i) :
    b.send f (X ⊔ Y) = b.send f X ⊔ b.send f Y := by
  obtain ⟨P,a,p,e,g⟩ := b.presentation f h X
  obtain ⟨Q,c,q,d,l⟩ := b.presentation f h Y
  rw [← g,← l,← e,← d,sup_sup_sup_comm,← Divided.cols,← b.frame.add p q,
    b.on_push f h _ ((b.T.C i).sup_mem p q),f.add p q,Divided.cols,sup_sup_sup_comm]

theorem sends_comap (t : Matrix k i ℤ) (X : b.space.Sub k) :
    b.send f (X.comap t) = (b.send f X).comap t := by
  obtain ⟨_,_,a,_,p,rfl⟩ := b.one_step X
  rw [b.on_pull f h a p,comap_eq_v,comap_eq_v,b.on_pull f h _ p]

theorem sends_inf (X Y : b.space.Sub i) :
    b.send f (X ⊓ Y) = b.send f X ⊓ b.send f Y := by
  obtain ⟨_,_,a,_,p,rfl⟩ := b.one_step X
  obtain ⟨_,_,c,_,q,rfl⟩ := b.one_step Y
  rw [b.on_pull f h a p,b.on_pull f h c q,← Divided.rows,← b.frame.direct p q,
    b.on_pull f h _ (b.T.directSum_mem_C _ p _ q),f.direct p q,Divided.rows]

theorem send_zero (i : Type) [Fintype i] : b.send f (⊥ : b.space.Sub i) = ⊥ := by
  simpa only [b.frame.zero,f.zero] using b.on_mark f h (b.T.bot_mem' i)

theorem full_send (i : Type) [Fintype i] : b.send f (⊤ : b.space.Sub i) = ⊤ := by
  simpa only [comap_submodule_eq_top] using b.on_pull f h (0 : Matrix i i ℤ) (b.T.bot_mem' i)

def extension (h : Divided N.toSubmoduleSystem) : Hom b.space.toSubmoduleSystem N.toSubmoduleSystem where
  app i _ := { toFun := b.send f, map_inf' := b.sends_inf f h, map_sup' := b.sends_sup f h
               map_bot' := b.send_zero f h i, map_top' := b.full_send f h i }
  app_map := b.sends_map f h
  app_comap := b.sends_comap f h

end Base

end CoveredGeometry
