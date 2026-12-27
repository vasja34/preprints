module

public import SmithEntropy.Primes

@[expose] public section
noncomputable section

/-! The joint target consists of every visible layer and the full normalized length at each fixed prime. -/

namespace SmithEntropy.Escape

open Finset Real Layers
variable {a b N r B : ℕ} {x : Profile}

def theta (a b : ℕ) : ℝ := (a:ℝ) / ((a:ℝ)+b)
def rho (a b : ℕ) : ℝ := (min a b : ℕ) / ((a:ℝ)+b)

structure Region (a b : ℕ) (c : Query → ℝ) (L : Prime → ℝ) : Prop where
  nonneg : ∀ q, 0 ≤ c q
  width : ∀ q, c q ≤ rho a b
  down : ∀ p : Prime, Antitone (fun k => c (p,k))
  partialSum : ∀ (p : Prime) (k : ℕ), (∑ j ∈ range k, c (p,j)) ≤ L p
  budget : ∀ s : Finset Prime, ∑ p ∈ s, L p * log p.val ≤ 2 * binEntropy (theta a b)

variable {c : Query → ℝ} {L : Prime → ℝ}

theorem Region.positive (h : Region a b c L) (p : Prime) : 0 ≤ L p := by
  simpa using h.partialSum p 0

def target (N : ℕ) (L : Prime → ℝ) (p : Prime) := ⌊(N:ℝ) * L p⌋₊
def base (N : ℕ) (c : Query → ℝ) (p : Prime) (j : ℕ) := ⌊(N:ℝ) * c (p,j)⌋₊
def solve (N : ℕ) (c : Query → ℝ) (L : Prime → ℝ) : Profile :=
  fun q => fill (base N c q.1) (target N L q.1) q.2

namespace Region

variable (h : Region a b c L)
include h

theorem base_down (N : ℕ) (p : Prime) : Antitone (base N c p) := rounded_down (h.down p)

theorem base_budget (N : ℕ) (p : Prime) (k : ℕ) :
    (∑ j ∈ range k, base N c p j) ≤ target N L p :=
  rounded_budget (c:=fun i => c (p,i)) (fun _ => h.nonneg _) (h.partialSum p) k

theorem close_at (N : ℕ) (q : Query) :
    ⌊(N:ℝ) * c q⌋₊ ≤ solve N c L q ∧ solve N c L q ≤ max 1 ⌊(N:ℝ) * c q⌋₊ :=
  close (h.base_down N q.1) (h.base_budget N q.1) _

theorem close_layer (n : 0 < N) (q : Query) :
    |(solve N c L q : ℝ) / N - c q| ≤ 1/N :=
  rounding_error n (h.nonneg _) (h.close_at _ _).1 (h.close_at _ _).2

theorem fit (p : Prime) (N : ℕ) :
    ∑ j ∈ range (target N L p), solve N c L (p,j) = target N L p :=
  complete (h.base_down _ p) (h.base_budget _ p)

omit h in
theorem local_sum_bound {t : ℕ} {y : Profile} (s : Finset Query) (p : Prime)
    (fit : ∑ j ∈ range t, y (p,j) = t)
    (last : ∀ j, t ≤ j → y (p,j) = 0) :
    (cost y s).factorization p.val ≤ t := by
  let u := takes p t
  let f : Query → ℕ := fun q => if q.1 = p then y q else 0
  have z : ∑ q ∈ u, f q = t := by
    unfold u takes
    rw [sum_image (show Set.InjOn (fun j => (p,j)) _ from fun _ _ _ _ e => congrArg Prod.snd e)]
    simpa [f] using fit
  rw [value_cost,←z]
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_union_right (s₁:=u) (s₂:=s))
    (f:=f) (fun _ _ _ => Nat.zero_le _))
  apply le_of_eq; symm
  apply sum_subset subset_union_left
  rintro ⟨r,j⟩ _ hq
  by_cases e : r = p
  · subst r
    have b : t ≤ j := le_of_not_gt fun k => hq ((mem_takes ..).mpr ⟨rfl,k⟩)
    simp [f,last j b]
  · simp [f,e]

theorem weight_le (N : ℕ) (s : Finset Query) (p : Prime) :
    (cost (solve N c L) s).factorization p.val ≤ target N L p :=
  local_sum_bound s p (h.fit p N) (fun _ e => eventually_empty _ _ _ e)

theorem budget_on (N : ℕ) (s : Finset Query) :
    log (cost (solve N c L) s) ≤ (N:ℝ) * (2 * binEntropy (theta a b)) := by
  rw [← total_log]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.budget (support (cost (solve N c L) s))) (Nat.cast_nonneg N))
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  rw [localLog,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (log_prime p).le
  exact (Nat.cast_le.mpr (h.weight_le N s p)).trans
    (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (h.positive _)))

theorem value (N : ℕ) (passed : Valid B r (solve N c L)) (p : Prime) :
    (order B (solve N c L)).factorization p.val = target N L p :=
  le_antisymm (h.weight_le N _ p) ((h.fit p N).ge.trans (partial_depth passed _ _))

end Region
end SmithEntropy.Escape
