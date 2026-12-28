module

public import FiniteMarks.Faces

@[expose] public section
noncomputable section
namespace FiniteMarks

open Set Metric

def fibre (K : Set Cube) (f : Cube → ℝ) (y : ℝ) : Set Cube :=
  K ∩ {x | f x = y}

def uncovered (K : Set Cube) (f : Cube → ℝ) (u : ℕ → Cube → ℝ) (m n : ℕ) : Set ℝ :=
  (f '' (K ∩ {x | simultaneous u m n x}))ᶜ

theorem uncovered_open {K : Set Cube} (hK : IsCompact K) {f : Cube → ℝ}
    (hf : Continuous f) {u : ℕ → Cube → ℝ} (hu : valid u) (m n : ℕ) :
    IsOpen (uncovered K f u m n) := by
  have c : IsClosed {x | simultaneous u m n x} := by
    simp only [simultaneous, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (hu i).1 continuous_const
  exact ((hK.inter_right c).image hf).isClosed.isOpen_compl

def rejects (K : Set Cube) (f : Cube → ℝ) (m n : ℕ) (d : ℝ) :=
  ∀ z : ℝ, ∃ u, valid u ∧ ∀ x ∈ K, |f x-z| < d → ¬simultaneous u m n x

theorem uniform_block {K : Set Cube} (hK : IsCompact K) {f : Cube → ℝ}
    (hf : Continuous f) (m : ℕ) (bad : ∀ y, ¬essential (fibre K f y) m) :
    ∃ n ≥ m, ∃ d > 0, rejects K f m n d := by
  classical
  have nozero (y : ℝ) : ∃ n ≥ m, ∃ u, valid u ∧
      ∀ x ∈ fibre K f y, ¬simultaneous u m n x := by
    have p := bad y
    unfold essential at p
    push Not at p
    exact p
  choose n mn u hu miss using nozero
  let U := fun y => uncovered K f (u y) m (n y)
  have op (y : ℝ) : IsOpen (U y) := uncovered_open hK hf (hu y) m (n y)
  have cov : f '' K ⊆ ⋃ i, U i := by
    intro y _
    apply mem_iUnion.mpr
    refine ⟨y,?_⟩
    rintro ⟨x,⟨a,z⟩,e⟩
    exact miss y x ⟨a,e⟩ z
  have hc := hK.image hf
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U op cov
  have cover : f '' K ⊆ ⋃ i : ↥s, U i := by
    intro y hy
    obtain ⟨i,mem⟩ := mem_iUnion.mp (hs hy)
    obtain ⟨hi,t⟩ := mem_iUnion.mp mem
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,t⟩
  obtain ⟨r,rp,ball⟩ := lebesgue_number_lemma_of_metric hc
    (fun i : ↥s => op i) cover
  refine ⟨m+s.sup n, by omega, r/3, by linarith, ?_⟩
  intro z
  by_cases hit : ∃ x ∈ K, |f x - z| < r/3
  · obtain ⟨a,ak,az⟩ := hit
    obtain ⟨i,hi⟩ := ball (f a) (mem_image_of_mem f ak)
    refine ⟨u i,hu i,?_⟩
    intro x xk xz all
    have q : f x ∈ U i := by
      apply hi
      rw [mem_ball, Real.dist_eq, abs_lt]
      rw [abs_lt] at az xz
      constructor <;> linarith
    apply q
    refine ⟨x,⟨xk,?_⟩,rfl⟩
    intro j low up
    have sup : n i ≤ s.sup n := Finset.le_sup i.property
    exact all j low (by omega)
  exact ⟨face,standard_faces,fun x hk hx => (hit ⟨x,hk,hx⟩).elim⟩

end FiniteMarks
