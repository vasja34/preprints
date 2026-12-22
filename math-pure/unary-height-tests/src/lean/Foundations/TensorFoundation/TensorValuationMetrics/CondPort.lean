-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module
public import TensorFoundation.TensorValuationMetrics.SumLeIsNonarchimedean
public import TensorFoundation.TensorValuationMetrics.LinearOrderKeyCondition
public import Mathlib.GroupTheory.Perm.ViaEmbedding

@[expose] public section

namespace hPowIdentitySumsOverCutAndInteriorCoordinates
open Finset MulUnusedSectionVarsTheory


open Classical
noncomputable section

def equivPermCondPort {X X' H : Type} (ε : X' × H ≃ X) (pm : H → Equiv.Perm X') (fl : Equiv.Perm H) : Equiv.Perm X :=
  (ε.symm.trans ((Equiv.prodCongrLeft pm).trans ((Equiv.refl _).prodCongr fl))).trans ε
@[simp] lemma equiv_perm_identity_cond_port {X X' H : Type} (ε : X' × H ≃ X) (pm fl o u) :
    equivPermCondPort ε pm fl (ε (o, u)) = ε (pm u o, fl u) := by simp [equivPermCondPort]

def condPort {D H : Type} (port : D × Bool ↪ H) (p : (D × Bool) × H) (b : Bool) : H := cond b (port p.1) p.2

end
end hPowIdentitySumsOverCutAndInteriorCoordinates
