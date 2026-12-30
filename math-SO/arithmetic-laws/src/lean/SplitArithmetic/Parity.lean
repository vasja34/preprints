import SplitArithmetic.Blocks

/-! Each jump in the filtration must have even dimension. -/
namespace SplitArithmetic.Flag
open Module
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {B : End ℚ V} {q : V →ₗ[ℚ] W} {d : ℚ}

def evenJumps (B : End ℚ V) (q : V →ₗ[ℚ] W) :=
  ∀ s, Even (finrank ℚ (layer B q (s+1)) - finrank ℚ (layer B q s))

theorem necessary {T : End ℚ W} (p : 0 < d) (u : respects B q T) (v : negative d T) :
    evenJumps B q := by
  intro s
  have a := even_part _ (u s) p v
  have b := even_part _ (u (s+1)) p v
  obtain ⟨i,c⟩ := a
  obtain ⟨j,e⟩ := b
  exact ⟨j-i,by omega⟩

variable [FiniteDimensional ℚ W]

theorem along_flag (e : evenJumps B q) (d : ℚ) (k : ℕ) :
    ∃ T : End ℚ W, (∀ i ≤ k, ∀ x ∈ layer B q i, T x ∈ layer B q i) ∧
      squaresOn d T (layer B q k) := by
  induction k with
  | zero =>
    refine ⟨0,fun i _ x _ => (layer B q i).zero_mem,?_⟩
    intro x h
    rw [zero,Submodule.mem_bot] at h
    simp [h]
  | succ k ih =>
    obtain ⟨T,u,s⟩ := ih
    obtain ⟨U,f,g,t⟩ := extend_block T (grows B q (Nat.le_succ k)) (u k le_rfl) s (e k)
    refine ⟨U,?_,t⟩
    intro i j x h
    rcases Nat.eq_or_lt_of_le j with rfl|l
    · exact g _ h
    rw [f _ (grows B q (Nat.le_of_lt_succ l) h)]
    exact u _ (Nat.le_of_lt_succ l) x h

theorem negative_criterion [FiniteDimensional ℚ V] (u : QuotientData B q) (p : 0 < d) :
    (∃ T, respects B q T ∧ negative d T) ↔ evenJumps B q := by
  refine ⟨fun ⟨_,a,b⟩ => necessary p a b,?_⟩
  intro e
  obtain ⟨T,g,h⟩ := along_flag e d (finrank ℚ V)
  have z := fills u
  rw [z] at h
  refine ⟨T,?_,fun x => h x Submodule.mem_top⟩
  intro j x v
  rcases le_total j (finrank ℚ V) with a|a
  · exact g j a x v
  exact grows B q a (by rw [z];exact Submodule.mem_top)

end SplitArithmetic.Flag
