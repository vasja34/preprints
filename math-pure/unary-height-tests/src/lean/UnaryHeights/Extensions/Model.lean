module

public import UnaryHeights.Extensions.Towers

@[expose] public section

noncomputable section
namespace LocalExtensions
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore
open scoped ENNReal NNReal
set_option maxHeartbeats 1400000
namespace Frame
variable {T : ArithmeticProofFramework.ClosedSubmoduleSystem} {N : CompleteMeasuredSubmoduleSystem.{0} ℤ} (f : Frame T N)
  {i k : Type} [Fintype i] [Fintype k] {X Y : T.Sub i} {Z : T.Sub k}

theorem tube_scale (s t : ℝ) (x : X ∈ T.C i) :
    f.scale s (f.j X) ⊔ f.scale t ((f.j T.o).pow i) =
      f.scale s (f.j X ⊔ f.scale (t - s) ((f.j T.o).pow i)) := by
  rw [f.scale_j s x,f.thick _ (T.scale_mem_C _ _ x),f.thick _ x]
  unfold subInProof
  rw [f.scale_j s (T.L_le_C _ (T.sup_scale_mem_L _ _ x)),T.scale_sup_scale s t X x]

def model : ArithmeticProofFramework.ClosedSubmoduleSystem where
  toLatticeSystem := f.scaled
  C := f.C
  L_le_C := by
    rintro i _ _ ⟨X,x,rfl⟩
    exact f.mem_c (T.L_le_C _ x)
  bot_mem' i _ := ⟨_,T.bot_mem' i,f.zero _⟩
  map_mem_C := by
    rintro i k _ _ t _ ⟨X,x,rfl⟩
    exact ⟨_,T.map_mem_C t X x,f.image t x⟩
  inf_comap_mem_C := by
    rintro i k _ _ t _ ⟨X,x,rfl⟩ _ ⟨Y,y,rfl⟩
    exact ⟨_,T.inf_comap_mem_C t X x Y y,f.pull t x y⟩
  directSum_mem_C := by
    rintro i k _ _ _ ⟨X,x,rfl⟩ _ ⟨Y,y,rfl⟩
    exact ⟨_,T.directSum_mem_C X x Y y,f.direct x y⟩
  scale t _ _ := f.scale t
  scale_mem_C := by
    rintro t i _ _ ⟨X,x,rfl⟩
    exact ⟨_,T.scale_mem_C t X x,(f.scale_j t x).symm⟩
  scale_eq_shift_neg := by
    intro t i _ X
    obtain ⟨x,rfl⟩ := (f.lat i).surjective X
    exact (f.scale_j t (in_c x)).trans ((congrArg f.j (T.scale_eq_shift_neg t x)).trans (f.shift_j _ _).symm)
  scale_le := by
    rintro t ht i _ _ ⟨X,x,rfl⟩
    exact (f.scale_j t x).trans_le ((f.ord (T.scale_mem_C _ _ x) x).mpr (T.scale_le t ht X x))
  scale_sup_scale := by
    rintro s t i _ _ ⟨X,x,rfl⟩
    exact f.tube_scale s t x
  sup_scale_mem_L := by
    rintro t i _ _ ⟨X,x,rfl⟩
    exact ⟨_,T.sup_scale_mem_L t X x,(f.thick t x).symm⟩
  rel_eq_iSup_rel_sup_scale := by
    rintro i _ _ ⟨X,x,rfl⟩ _ ⟨Y,y,rfl⟩
    exact f.exact_index x y
  limit S h e := f.tower S h e
  tails := by
    rintro i _ _ ⟨X,x,rfl⟩
    exact f.tail x

theorem typical {p : ℕ} (h : T.SubmoduleSystemSubCondition p) : f.model.SubmoduleSystemSubCondition p := by
  rintro i _ _ _ ⟨X,x,rfl⟩ q hq
  exact (f.image _ x).symm.trans ((congrArg f.j (h X x q hq)).trans (f.scale_j _ x).symm)

theorem pure (x : T.IsPure X) : f.model.IsPure (f.j X) := by
  refine ⟨f.mem_c x.1, ((f.ord x.1 h_ss_identity_mem).mpr x.2.1).trans_eq (f.origin i),?_⟩
  intro t ht
  change f.j X ⊓ f.scale t ((f.j T.o).pow i) = f.scale t (f.j X)
  rw [f.basis,← f.meet x.1 (T.scale_mem_C _ _ h_ss_identity_mem),x.2.2 t ht,f.scale_j t x.1]

theorem rank (x : X ∈ T.C i) : f.model.localRank (f.j X) = T.localRank X := by
  change (N.rel (f.j X) (f.scale 1 ((f.j T.o).pow i))).toReal = _
  rw [f.basis,f.rel x (T.scale_mem_C _ _ h_ss_identity_mem)]
  rfl

end Frame
end LocalExtensions
