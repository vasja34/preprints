module

public import AbsoluteShtuka.Construction.FixedRanks

@[expose] public section


noncomputable section
namespace AbsoluteShtuka.Construction
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.RadialMetricAction

-- Restrict the freedom left by A6 on non-admissible labels.
def replaceCuts {K : Type} [Field K] (B : GaussianGeometry K)
    (H : PartitionPath MixedAlphabetIndex → B.M.F) (e : ∀ x, x.IsFinitelySupportedFiltration → H x = B.F x) : GaussianGeometry K where
  M := B.M
  mass := B.mass
  F := H
  act := B.act
  rank_act := B.rank_act
  act_step_eq_step_move g x a hx := by rw [e x hx, e _ (hx.move g.2), B.act_step_eq_step_move g x a hx]
  chain := by
    intro I x y hx hy h a b c ha hb hc r t
    rw [e _ hx, e _ hy]
    exact B.chain I x y hx hy h a b c ha hb hc r t
  normal x y hx hy := by rw [e x hx, e y hy]; exact B.normal x y hx hy
  scale c x hc hx := by
    obtain ⟨I,h⟩ := hx
    have pos : 0 < (c : ℝ) := by exact_mod_cast pos_of_ne_zero hc
    rw [e _ ⟨I,h.dilate_of_pos pos⟩, e _ ⟨I,h⟩, B.scale _ _ hc ⟨I,h⟩]
  add I J x y h k dis := by
    rw [e _ ⟨_,h.add k dis⟩, e x ⟨I,h⟩, e y ⟨J,k⟩, B.add _ _ _ _ h k dis]
  lift c I x h := by
    erw [e _ ⟨I,h.lift c.2⟩, e _ ⟨I,PartitionPath.zero_le_one_move le_rfl⟩, e x ⟨I,h⟩, B.lift c I x h]
  dist_lift c I x y h k := by
    erw [e _ ⟨I,h.lift c.2⟩, e _ ⟨I,k.lift c.2⟩, e x ⟨I,h⟩, e y ⟨I,k⟩, B.dist_lift _ _ _ _ h k]
  power := by
    intro m c ρ κ _ _ v x a hx
    have l := fun i => e _ (c.of_fn_in_proof (hx i)).1
    have r := fun i => e _ (c.of_fn_in_proof (hx i)).2
    simp only [l,r]
    exact B.power c v x a hx

def normalize (A : ArithmeticGaussianGeometry) : ArithmeticGaussianGeometry := { A with
  res := fun p => replaceCuts (A.res p) (fun x => A.reduceFiltration p (A.F x))
    (fun _ hx => A.reduction_filtration p hx)
  red_step_F := fun _ _ _ _ => rfl }

theorem normalized_step (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (x : PartitionPath MixedAlphabetIndex) (a : ℝ) :
    (normalize A).red p ((A.F x).step a) = (((normalize A).res p).F x).step a := rfl

#print axioms replaceCuts
#print axioms normalized_step
end AbsoluteShtuka.Construction
