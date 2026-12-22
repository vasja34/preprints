module

public import UnaryHeights.Extensions.Lattice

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

open Classical in
def read (U : N.Sub i) : T.Sub i := if h : U ∈ f.C i then ((f.cl i).symm ⟨U,h⟩).val else ⊥

theorem read_eq (hx : X ∈ T.C i) : f.read (f.j X) = X := by
  rw [read,dite_eq_left (f.mem_c hx)]
  exact congrArg (fun x : T.C i => x.val) ((f.cl i).symm_apply_apply ⟨X,hx⟩)

def scale (s : ℝ) (U : N.Sub i) : N.Sub i := f.j (T.scale s (f.read U))

theorem scale_j (s : ℝ) (hx : X ∈ T.C i) : f.scale s (f.j X) = f.j (T.scale s X) := by
  rw [scale,f.read_eq hx]

theorem basis (s : ℝ) (i : Type) [Fintype i] :
    f.scale s ((f.j T.o).pow i) = f.j (T.scale s (T.o.pow i)) := by
  rw [← f.origin,f.scale_j _ h_ss_identity_mem]

theorem thick (s : ℝ) (hx : X ∈ T.C i) :
    f.j X ⊔ f.scale s ((f.j T.o).pow i) = f.j (T.subInProof s X) := by
  rw [f.basis,← f.add hx (T.scale_mem_C _ _ h_ss_identity_mem)]
  rfl

theorem tower (A : ℕ → N.Sub i) (h : ∀ n, A n ∈ f.L i)
    (e : ∀ n : ℕ, A n = A (n+1) ⊔ f.scale n ((f.j T.o).pow i)) :
    ∃ U ∈ f.C i, ∀ n : ℕ, U ⊔ f.scale n ((f.j T.o).pow i) = A n := by
  choose S m eq using (show ∀ n, ∃ X ∈ T.L i, f.j X = A n from h)
  have c (n) := T.L_le_C _ (m n)
  have coh (n : ℕ) : S n = T.subInProof n (S (n+1)) := by
    apply f.inj (c n) (T.L_le_C _ (T.sup_scale_mem_L _ _ (c _)))
    erw [← f.thick n (c (n+1)),eq,eq]
    exact e n
  obtain ⟨X,hx,g⟩ := T.limit S m coh
  refine ⟨_,f.mem_c hx,fun n => ?_⟩
  rw [f.thick n hx]
  exact (congrArg f.j (g n)).trans (eq n)

theorem tail (hx : X ∈ T.L i) :
    Filter.Tendsto (fun r : ℝ => N.rel (f.j X) (f.scale (-r) ((f.j T.o).pow i)) +
      N.rel (f.scale r ((f.j T.o).pow i)) (f.j X)) Filter.atTop (nhds 0) := by
  simp only [f.basis,f.rel (T.L_le_C _ hx) (T.scale_mem_C _ _ h_ss_identity_mem),
    f.rel (T.scale_mem_C _ _ h_ss_identity_mem) (T.L_le_C _ hx)]
  exact T.tails X hx

theorem exact_index (hx : X ∈ T.C i) (hy : Y ∈ T.C i) :
    N.rel (f.j X) (f.j Y) = ⨆ n : ℕ,
      N.rel (f.j X ⊔ f.j Y ⊔ f.scale n ((f.j T.o).pow i)) (f.j Y ⊔ f.scale n ((f.j T.o).pow i)) := by
  rw [f.rel hx hy,T.rel_eq_iSup_rel_sup_scale X hx Y hy]
  refine iSup_congr fun n => ?_
  have h := (T.C i).sup_mem hx hy
  rw [← f.add hx hy,f.thick _ h,f.thick _ hy]
  exact (f.rel (T.L_le_C _ (T.sup_scale_mem_L n _ h)) (T.L_le_C _ (T.sup_scale_mem_L n _ hy))).symm

end Frame
end LocalExtensions
