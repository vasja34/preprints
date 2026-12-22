module

public import Borrowing.Compact

@[expose] public section

/-! Two games. The catalyst is chosen first in both. -/
noncomputable section
namespace Borrowing
open Real Filter Topology
variable {m n : ℕ} {X : Type*}

def worst (w : Catalyst n) (r p : X → Spectrum m) := ⨆ x, cost w (r x) (p x)
def game (n : ℕ) (r p : X → Spectrum m) := ⨅ w : Catalyst n, worst w r p
def borrowGame (m n : ℕ) [NeZero m] := game n (fun _ => purePair m) (id : Spectrum m → Spectrum m)
def exchangeGame (m n : ℕ) := game n (Prod.fst : Spectrum m × Spectrum m → Spectrum m) Prod.snd

theorem cost_le_two (w : Catalyst n) (r p : Spectrum m) : cost w r p ≤ 2 := by
  nlinarith only [overlap_cost w r p,overlap_nonneg w r p,sq_nonneg (cost w r p-1)]

theorem cost_le_worst (w : Catalyst n) (r p : X → Spectrum m) (x : X) :
    cost w (r x) (p x) ≤ worst w r p :=
  le_ciSup (show BddAbove (Set.range fun x => cost w (r x) (p x)) from ⟨2,by
    rintro _ ⟨y,rfl⟩
    exact cost_le_two w _ _⟩) x

theorem game_le [Nonempty X] (w : Catalyst n) (r p : X → Spectrum m) :
    game n r p ≤ worst w r p := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ciInf_le ⟨0,?_⟩ w
  rintro _ ⟨v,rfl⟩
  exact (cost_nonneg _ _ _).trans (cost_le_worst v r p x)

theorem game_extrema [NeZero n] [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {r p : X → Spectrum m} (hr : Continuous r) (hp : Continuous p) :
    (∀ w : Catalyst n, ∃ x, cost w (r x) (p x) = worst w r p) ∧
    ∃ w : Catalyst n, worst w r p = game n r p := by
  constructor
  · intro w
    exact maximum_attained (f:=fun x => cost w (r x) (p x)) (continuous_cost continuous_const hr hp)
  · apply minimum_attained (f:=fun w : Catalyst n => worst w r p)
    exact continuous_maximum (f:=fun (w : Catalyst n) x => cost w (r x) (p x))
      (continuous_cost continuous_fst (hr.comp continuous_snd) (hp.comp continuous_snd))

theorem game_estimate [NeZero m] [NeZero n] (hl : 56 ≤ log n) (r p : X → Spectrum m)
    (x : X) (he : gap (r x) (p x) = log m) :
    π*log m - budget m/√(log n) ≤ log n*game n r p ∧
    log n*game n r p ≤ π*log m + budget m/√(log n) := by
  let _ : Nonempty X := ⟨x⟩
  have hh : 0 ≤ log n := by linarith
  have h := (uniform_entropy_estimate m n hl (r x) (p x)).1
  rw [he] at h
  have hn : best n (r x) (p x) ≤ game n r p :=
    le_ciInf fun w => (best_le w (r x) (p x)).trans (cost_le_worst w r p x)
  refine ⟨h.trans (mul_le_mul_of_nonneg_left hn hh),?_⟩
  apply (mul_le_mul_of_nonneg_left (game_le (sine n) r p) hh).trans
  unfold worst
  rw [Real.mul_iSup_of_nonneg hh]
  refine ciSup_le fun y => ?_
  exact (uniform_entropy_estimate m n hl (r y) (p y)).2.2.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (gap_le_log (r y) (p y)) pi_pos.le) _)

theorem minimax (m n : ℕ) [NeZero m] [NeZero n] (hl : 56 ≤ log n) :
    (π*log m - budget m/√(log n) ≤ log n*borrowGame m n ∧
    log n*borrowGame m n ≤ π*log m + budget m/√(log n)) ∧
    (π*log m - budget m/√(log n) ≤ log n*exchangeGame m n ∧
    log n*exchangeGame m n ≤ π*log m + budget m/√(log n)) := by
  have he : gap (purePair m) (uniform m) = log m := by rw [gap_pure,uniform_entropy]
  exact ⟨game_estimate hl (fun _ => purePair m) id (uniform m) he,
    game_estimate hl Prod.fst Prod.snd (purePair m,uniform m) he⟩

theorem minimax_limits (m : ℕ) [NeZero m] :
    Tendsto (fun n : ℕ => log (n+1 : ℕ)*borrowGame m (n+1)) atTop (𝓝 (π*log m)) ∧
    Tendsto (fun n : ℕ => log (n+1 : ℕ)*exchangeGame m (n+1)) atTop (𝓝 (π*log m)) :=
  ⟨from_bounds m fun n h => (minimax m (n+1) h).1,
   from_bounds m fun n h => (minimax m (n+1) h).2⟩

end Borrowing
