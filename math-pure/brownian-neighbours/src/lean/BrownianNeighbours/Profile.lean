module

public import BrownianNeighbours.Heat

@[expose] public section
noncomputable section
namespace BrownianNeighbours

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]


theorem growth {C D : L} (cd : C ≤ D) (A : L) :
    val (C ⊓ A) ≤ val (D ⊓ A) ∧ val (D ⊓ A) - val (C ⊓ A) ≤ val D - val C := by
  refine ⟨strict.monotone (inf_le_inf_right A cd), ?_⟩
  linarith [strict.monotone (sup_le_sup_right cd A),
    val_sup_add_val_inf C A, val_sup_add_val_inf D A]

theorem nested_bound {C D : L} (cd : C ≤ D) (A B : L) :
    |missing D A B - missing C A B| ≤ val D - val C := by
  obtain ⟨a,b⟩ := growth cd A
  obtain ⟨c,d⟩ := growth cd B
  unfold missing
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem bottom_missing (A B : L) : missing ⊥ A B = 0 := by
  simp [missing, CompleteRankLattice.val_bot]

theorem profile_bounds {C D A B : L} (cd : C ≤ D) (ab : A ⊓ B = ⊥) (d : Splits D A B) :
    0 ≤ missing C A B ∧ missing C A B ≤ min (val C) (val D - val C) := by
  refine ⟨missing_nonneg ab C, le_min ?_ ?_⟩
  · have z := (abs_le.mp (nested_bound (bot_le : ⊥ ≤ C) A B)).2
    rwa [bottom_missing, CompleteRankLattice.val_bot, sub_zero, sub_zero] at z
  have z := (abs_le.mp (nested_bound cd A B)).1
  rw [(zero_iff_split ab D).mpr d] at z
  linarith

def admissible (H : ℝ → ℝ) : Prop :=
  H 0 = 0 ∧ H 1 = 0 ∧ (∀ p ∈ Set.Icc (0:ℝ) 1, 0 ≤ H p) ∧
    ∀ p q, 0 ≤ p → p ≤ q → q ≤ 1 → |H q - H p| ≤ q - p

def diagonal (D : ℝ → ℝ) : Prop :=
  D 0 = 0 ∧ D 1 = 1 ∧ (∀ p ∈ Set.Icc (0:ℝ) 1, D p ≤ p) ∧
    ∀ p q, 0 ≤ p → p ≤ q → q ≤ 1 → D p ≤ D q ∧ D q - D p ≤ 2 * (q - p)

theorem diagonal_form (H : ℝ → ℝ) : admissible H ↔ diagonal (fun p => p - H p) := by
  unfold admissible diagonal
  constructor
  · rintro ⟨h0,h1,h,hh⟩
    refine ⟨by linarith, by linarith, fun p hp => sub_le_self _ (h p hp), ?_⟩
    intro p q a b c
    obtain ⟨x,y⟩ := abs_le.mp (hh p q a b c)
    constructor <;> linarith
  rintro ⟨h0,h1,h,hh⟩
  refine ⟨by linarith, by linarith, fun p hp => by linarith [h p hp], ?_⟩
  intro p q a b c
  obtain ⟨x,y⟩ := hh p q a b c
  apply abs_le.mpr
  constructor <;> linarith

theorem section_bound {H : ℝ → ℝ} (f : admissible H) (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    H p ≤ min p (1 - p) := by
  obtain ⟨h0,h1,_,hh⟩ := f
  exact le_min (by linarith [(abs_le.mp (hh 0 p le_rfl hp.1 hp.2)).2])
    (by linarith [(abs_le.mp (hh p 1 hp.1 hp.2 le_rfl)).1])

theorem opposite_gate (p : ℝ) :
    p - max (p-1/2) 0 - max (p-1/2) 0 = min p (1-p) := by
  rcases le_total p (1/2) with h|h
  · rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    ring
  rw [max_eq_left (by linarith), min_eq_right (by linarith)]
  ring

theorem select_loss {p r : ℝ} (a : 0 < p) (b : p < 1) (u : 0 ≤ r) (v : r ≤ min p (1-p)) :
    ∃ f : ℝ, 0 ≤ f ∧ f ≤ 1 ∧ f * (p - max (p-1/2) 0 - max (p-1/2) 0) = r := by
  have pos : 0 < min p (1-p) := lt_min a (by linarith)
  exact ⟨r / min p (1-p), div_nonneg u pos.le, (div_le_one pos).mpr v,
    by rw [opposite_gate,div_mul_cancel₀ r pos.ne']⟩

theorem orbit_obstruction {H : ℝ → ℝ} (f : admissible H) (q : ℝ) (a : 0 ≤ q) (b : q ≤ 1/2) :
    |q - 1/4| ≤ (1/4 - H q) - (0 - H (1/2)) := by
  have u := f.2.2.1 (1/2) ⟨by norm_num, by norm_num⟩
  have d := (abs_le.mp (f.2.2.2 q (1/2) a b (by norm_num))).1
  have v := (le_min_iff.mp (section_bound f q ⟨a,by linarith⟩)).1
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end BrownianNeighbours
