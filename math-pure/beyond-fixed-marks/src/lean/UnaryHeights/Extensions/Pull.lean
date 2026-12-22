module

public import UnaryHeights.Extensions.Torsion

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

def inverse (S : Sublattice (T.Sub i)) (sub : S ≤ T.C i) (U : Sublattice (N.Sub i)) :
    Sublattice (T.Sub i) where
  carrier := {x | x ∈ S ∧ f.j x ∈ U}
  supClosed' := fun _ h _ k => ⟨S.sup_mem h.1 k.1,by
    rw [f.add (sub h.1) (sub k.1)]
    exact U.sup_mem h.2 k.2⟩
  infClosed' := fun _ h _ k => ⟨S.inf_mem h.1 k.1,by
    rw [f.meet (sub h.1) (sub k.1)]
    exact U.inf_mem h.2 k.2⟩

variable (R : Pair f.model)

theorem pre_limit (S : ℕ → T.Sub i) (s : ∀ n, S n ∈ T.L i)
    (m : ∀ n, f.j (S n) ∈ R.lat i) (e : ∀ n : ℕ, S n = T.subInProof n (S (n+1))) :
    ∃ X, (X ∈ T.C i ∧ f.j X ∈ R.cl i) ∧ ∀ n : ℕ, T.subInProof n X = S n := by
  have c := fun n => T.L_le_C _ (s n)
  obtain ⟨X,x,h⟩ := T.limit S s e
  have g (n : ℕ) : f.j (S n) = f.model.subInProof n (f.j (S (n+1))) :=
    (congrArg f.j (e n)).trans (f.thick n (c _)).symm
  obtain ⟨Y,y,k⟩ := R.limit (fun n => f.j (S n)) m g
  have eq : f.j X = Y := unique_limit (T:=f.model) (f.mem_c x) (R.inside i y)
    fun n => (f.thick n x).trans ((congrArg f.j (h n)).trans (k n).symm)
  exact ⟨X,⟨x,eq.symm ▸ y⟩,h⟩

def backward : Pair T where
  lat i _ := f.inverse (T.L i) (T.L_le_C i) (R.lat i)
  cl i _ := f.inverse (T.C i) le_rfl (R.cl i)
  small _ _ _ h := h.1
  inside _ _ _ h := h.1
  sub i _ _ h := ⟨T.L_le_C i h.1,R.sub _ h.2⟩
  basic i _ := ⟨T.pow_mem i,by rw [f.origin]; exact R.basic i⟩
  inv t X h Y k := ⟨T.inf_comap_mem t _ h.1 _ k.1,by
    rw [f.pull t (T.L_le_C _ h.1) (T.L_le_C _ k.1)]
    exact R.inv t _ h.2 _ k.2⟩
  add t X h Y k := ⟨T.map_sup_mem t _ h.1 _ k.1,by
    rw [f.add_map t ⟨X,h.1⟩ ⟨Y,k.1⟩]
    exact R.add t _ h.2 _ k.2⟩
  split := by
    intro j l _ _ _ t s e
    constructor
    · intro X h
      exact ⟨(T.map_mem' t s e).1 _ h.1,by
        rw [f.image t (T.L_le_C _ h.1)]
        exact (R.split t s e).1 _ h.2⟩
    · intro X h
      exact ⟨(T.map_mem' t s e).2 _ h.1,by
        rw [f.split t s e (T.L_le_C _ h.1)]
        exact (R.split t s e).2 _ h.2⟩
  sum X h Y k := ⟨T.directSum_mem _ h.1 _ k.1,by
    rw [f.direct (T.L_le_C _ h.1) (T.L_le_C _ k.1)]
    exact R.sum _ h.2 _ k.2⟩
  closed := by
    intro l _ X Y h t
    have b := T.closed X Y (fun n => (h n).1) t
    refine ⟨b,R.closed (fun n => f.j (X n)) _ (fun n => (h n).2) ?_⟩
    have a := fun n => T.L_le_C _ (h n).1
    have d := T.L_le_C _ b
    exact t.congr' (Filter.Eventually.of_forall fun n =>
      congrArg₂ (· + ·) (f.rel (a n) d).symm (f.rel d (a n)).symm)
  shift t _ _ X h := ⟨h_s_tendsto_mem t h.1,by
    rw [← f.scale_j t (T.L_le_C _ h.1)]
    exact R.shift _ _ h.2⟩
  zero i _ := ⟨T.bot_mem' i,by rw [f.zero]; exact R.zero i⟩
  map t _ h := ⟨T.map_mem_C t _ h.1,by rw [f.image t h.1]; exact R.map t _ h.2⟩
  pull t _ h _ k := ⟨T.inf_comap_mem_C t _ h.1 _ k.1,by rw [f.pull t h.1 k.1]; exact R.pull t _ h.2 _ k.2⟩
  diag _ h _ k := ⟨T.directSum_mem_C _ h.1 _ k.1,by rw [f.direct h.1 k.1]; exact R.diag _ h.2 _ k.2⟩
  scale t _ _ _ h := ⟨T.scale_mem_C t _ h.1,by rw [← f.scale_j t h.1]; exact R.scale t _ h.2⟩
  thicken t _ _ _ h := ⟨T.sup_scale_mem_L t _ h.1,by erw [← f.thick t h.1]; exact R.thicken t _ h.2⟩
  limit S h e := f.pre_limit R S (fun n => (h n).1) (fun n => (h n).2) e

end Frame
end LocalExtensions
