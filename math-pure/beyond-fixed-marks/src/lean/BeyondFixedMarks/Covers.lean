module

public import BeyondFixedMarks.Blocks
public import BeyondFixedMarks.Cuts
public import UnaryHeights.Minimality.Window

@[expose] public section

noncomputable section
namespace BeyondFixedMarks
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem RankComparison

def sums (u : ℕ → Unary) : ℕ → Unary
  | 0 => .bot Unit
  | n+1 => (sums u n).sup (u n)

def Sees (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (u : ℕ → Unary) : Prop :=
  (⨆ n, A.red p (ev A (sums u n))) = ⊤

theorem sums_mono (A : ArithmeticGaussianGeometry) (u : ℕ → Unary) :
    Monotone (fun k => ev A (sums u k)) :=
  monotone_nat_of_le_succ fun k => show ev A (sums u k) ≤ ev A (sums u k) ⊔ ev A (u k) from le_sup_left

theorem sums_join (A : ArithmeticGaussianGeometry) (u : ℕ → Unary) :
    (⨆ n, ev A (sums u n)) = ⨆ n, ev A (u n) := by
  apply le_antisymm
  · refine iSup_le fun n => ?_
    induction n with
    | zero => exact bot_le
    | succ k ih => exact sup_le ih (le_iSup (fun j => ev A (u j)) k)
  · exact iSup_le fun n => le_iSup_of_le (n+1)
      (show ev A (u n) ≤ ev A (sums u n) ⊔ ev A (u n) from le_sup_right)

theorem syntax_bridge (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (u : ℕ → Unary) :
    Sees A p u ↔ Shadow A p u := by
  rw [Sees,← red_join A p (sums_mono A u).directed_le, sums_join,shadow,Covers]
  constructor
  · intro h
    apply eq_of_le_of_rank_ge (M := A.M) le_top
    rw [← A.rank_red p (⨆ n, ev A (u n)),h]
    exact A.mass.le.trans (A.res p).mass.ge
  · intro h
    rw [h,A.red_eq_top]

theorem ascending (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (u : ℕ → Unary)
    (m : Monotone (fun n => ev A (u n))) :
    Shadow A p u ↔ (⨆ n, A.red p (ev A (u n))) = ⊤ := by
  rw [← syntax_bridge,Sees,← red_join A p m.directed_le,
    ← red_join A p (sums_mono A u).directed_le,sums_join]

theorem gap (A : ArithmeticGaussianGeometry) (u : ℕ → Unary)
    (m : Monotone (fun n => ev A (u n))) :
    Covers A u ↔ ¬ ∃ d : ℝ, 0 < d ∧ ∀ n, d ≤ 1 - num A (u n) := by
  constructor
  · rintro yes ⟨d,hd,h⟩
    have b : rank (M := A.M) (⨆ n, ev A (u n)) ≤ 1-d := by
      refine (CompleteRankLattice.is_lub_gt m.directed_le).2 ?_
      rintro _ ⟨n,rfl⟩
      change num A (u n) ≤ 1-d
      linarith [h n]
    rw [show (⨆ n, ev A (u n)) = ⊤ from yes,show rank (⊤ : A.M.Sub Unit) = 1 from A.mass] at b
    linarith
  · intro h
    unfold Covers
    by_contra ne
    have b := strict_mono_rank (M := A.M) (lt_of_le_of_ne le_top ne)
    rw [show rank (⊤ : A.M.Sub Unit) = 1 from A.mass] at b
    exact h ⟨_,sub_pos.mpr b,fun n => sub_le_sub_left
      (strict_mono_rank.monotone (le_iSup (fun j => ev A (u j)) n)) _⟩

theorem series (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (x : Unary)
    (s : Schedule) (h : num A x < 1) :
    Shadow A p (chain x s) ↔ ¬ Summable (s.load (num A x)) := by
  rw [shadow,gap _ _ (chain_mono A x s),← s.gap_iff (box A x).1 h]
  simp only [chain_rank]

theorem rank_one (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (x : Unary)
    (s : Schedule) (h : num A x = 1) :
    Shadow A p (chain x s) ↔ ∃ k, 0 < s.count k := by
  rw [shadow,gap _ _ (chain_mono A x s),← s.full_iff]
  simp only [chain_rank,h]

theorem no_finite (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (x : Unary)
    (s : Schedule) (h : num A x < 1) (k : ℕ) :
    A.red p (ev A (chain x s k)) ≠ ⊤ := by
  intro e
  have b := s.miss_pos (box A x).1 h k
  rw [← chain_rank,num,← A.rank_red p,e,show rank (⊤ : (A.res p).M.Sub Unit) = 1 from
    (A.res p).mass] at b
  exact (lt_irrefl _) (by simpa only [sub_self] using b : (0:ℝ) < 0)

theorem exact_cut (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (x : Unary)
    {c : ℝ} (hc : 0 < c) (lt : c < 1) (b : Bool) :
    Shadow A p (chain x (schedule c b)) ↔
      (if b then c < num A x else c ≤ num A x) := by
  rcases (box A x).2.eq_or_lt with e | l
  · rw [rank_one _ _ _ _ e,e]
    exact iff_of_true ⟨0,budget_pos hc _⟩ (by split <;> first | exact lt | exact lt.le)
  · rw [series _ _ _ _ l,cut_law hc lt (box A x).1]

theorem tie (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (x : Unary)
    {c : ℝ} (hc : 0 < c) (lt : c < 1) :
    Shadow A p (chain x (schedule c false)) ∧ ¬ Shadow A p (chain x (schedule c true))
      ↔ num A x = c := by
  rw [exact_cut _ _ _ hc lt,exact_cut _ _ _ hc lt]
  simp only [Bool.false_eq_true,↓reduceIte,not_lt]
  exact le_antisymm_iff.symm.trans eq_comm

theorem at_half (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :
    Shadow A p (chain (gauge 0) (schedule (1/2) false)) ∧
    ¬ Shadow A p (chain (gauge 0) (schedule (1/2) true)) :=
  (tie _ _ _ (by norm_num) (by norm_num)).mpr (MinimalSystems.half A)

theorem repeated (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :
    ¬ Shadow A p (fun _ => gauge 0) := by
  rw [shadow,Covers,iSup_const]
  intro e
  have h := MinimalSystems.half A
  rw [num,e,show rank (⊤ : A.M.Sub Unit) = 1 from A.mass] at h
  norm_num at h

end BeyondFixedMarks
