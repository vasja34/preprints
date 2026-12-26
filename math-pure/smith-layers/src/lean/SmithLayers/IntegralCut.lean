module

public import SmithLayers.Coordinate
public import SmithLayers.Padded

@[expose] public section

noncomputable section
namespace SmithLayers.Weighted
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Integral Finset
open scoped ENNReal

open Pascal
variable {n : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]

/-- The full input and its two triangular blocks survive as an integral
change, even for an arbitrary finite list of level statistics. -/
theorem cut_panel (n : ℕ) (f : ℕ → Z → ℤ) :
    Reform (cut n f) (pad (Pivots n) (FreeTags n) (panel n f)) := by
  apply (extract_natural n f).reform (extract_bijective n f ℤ)
  intro G _ x
  rw [pad_test]
  exact reduction_test f x

theorem cut_reduce {W : Type} [Fintype W] [DecidableEq W]
    {q : W → ℤ} {f : ℕ → Z → ℤ}
    (e : Reform (panel n f) (Matrix.diagonal q)) :
    Reform (cut n f) (Matrix.diagonal (padded (Pivots n) (FreeTags n) q)) :=
  (cut_panel n f).trans ((e.pad _ _).trans (pad_diagonal _ _ _))

def plain (_ : ℕ) : Empty → ℤ := Empty.elim

def baseEntries (n : ℕ) : Fin 3 → ℤ :=
  if n = 1 then ![2,0,0] else if n = 2 then ![3,3,0]
  else ![(content (n+1) : ℤ), (content (n+1) : ℤ), ((content (n+1)*eps n : ℕ) : ℤ)]

def normal (n : ℕ) (G : Type) [AddCommGroup G] (w : Tails Empty → G) : Fin 3 → G :=
  let x := w (.inl 0)
  let y := w (.inl 1)
  let z := -w (.inl 2)
  if n = 1 then ![x + 2 • y - 4 • z,y,z]
  else if n = 2 then ![x - 10 • z,y-z,z] else ![x,y-z,z]

theorem normal_natural (n : ℕ) : Natural (normal n) := by
  intro G H _ _ f x i
  unfold normal
  dsimp only
  split_ifs <;> fin_cases i <;> simp

theorem normal_inverse (n : ℕ) (G : Type) [AddCommGroup G] :
    Function.Bijective (normal n G) := by
  let inv : (Fin 3 → G) → Tails Empty → G := fun w =>
    Sum.elim (if n = 1 then ![w 0 - 2 • w 1 + 4 • w 2,w 1,-w 2]
      else if n = 2 then ![w 0 + 10 • w 2,w 1+w 2,-w 2]
      else ![w 0,w 1+w 2,-w 2]) Empty.elim
  refine Function.bijective_iff_has_inverse.mpr ⟨inv,?_,?_⟩
  · intro x
    funext i
    rcases i with i|i
    · fin_cases i <;> simp only [inv,normal] <;> split_ifs <;> simp; abel
    · exact i.elim
  · intro x
    funext i
    fin_cases i <;> simp only [inv,normal] <;> split_ifs <;> simp; abel

theorem plain_relations (n : ℕ) (G : Type) [AddCommGroup G] (w : Tails Empty → G) :
    act (panel n plain) w = 0 ↔ relations n (w (.inl 0)) (w (.inl 1)) (-w (.inl 2)) := by
  have e : value n plain w = heavyTail n (w (.inl 1)) (-w (.inl 2)) := by
    funext d
    simp [value,heavyTail,last]
  rw [panel_test, e, bridge]

theorem three_rows (a : 1 ≤ n) :
    Reform (panel n plain) (Matrix.diagonal (baseEntries n)) := by
  apply (normal_natural n).reform (normal_inverse n ℤ)
  intro G _ w
  rw [plain_relations, diagonal, funext_iff, Fin.forall_fin_succ]
  by_cases i : n = 1
  · subst n
    simp [small_two,normal,baseEntries,Fin.forall_fin_succ]
    norm_cast
  by_cases j : n = 2
  · subst n
    simp [small_three,normal,baseEntries,Fin.forall_fin_succ]
    norm_cast
  rw [smith_layers (by omega)]
  simp [normal,baseEntries,i,j,Fin.forall_fin_succ]
  norm_cast
  intro _ _
  rfl

abbrev Positions (n : ℕ) := Pivots n ⊕ FreeTags n ⊕ Fin 3

def entries (n : ℕ) : Positions n → ℤ :=
  padded (Pivots n) (FreeTags n) (baseEntries n)

theorem cut_diagonal (a : 1 ≤ n) :
    Reform (cut n plain) (Matrix.diagonal (entries n)) :=
  cut_reduce (three_rows a)

end SmithLayers.Weighted
