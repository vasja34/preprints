module

public import SmithEntropy.Tail

@[expose] public section
noncomputable section

/-! A larger prescribed order divisible by the rounded order can be used without worsening any layer estimate. -/

namespace SmithEntropy.Escape

open Finset Real Layers
variable {a b N r B : ℕ} {x : Profile}
open Filter Topology
variable {c : Query → ℝ} {L : Prime → ℝ} {X : ℕ → Profile}
variable {s : ℝ} {m d : ℕ}

def withOrder (N : ℕ) (c : Query → ℝ) (d : ℕ) : Profile :=
  fun q => fill (base N c q.1) (d.factorization q.1.val) q.2

theorem prescribe (ha : 0 < a) (hb : 0 < b) (h : Region a b c L) (m : ℕ)
    (hd : 0 < d) (small : d ≤ bound a b m)
    (roomy : ∀ p, target (rank a b m) L p ≤ d.factorization p.val) :
    let N := rank a b m
    let y := withOrder N c d
    Valid (bound a b m) (room a b m) y ∧ order (bound a b m) y = d ∧
    ∀ q, ⌊(N:ℝ)*c q⌋₊ ≤ y q ∧ y q ≤ max 1 ⌊(N:ℝ)*c q⌋₊ := by
  let N := rank a b m
  let y := withOrder N c d
  have pos : (0:ℝ) < N := by exact_mod_cast (rank_pos (b:=b) ha m)
  have space (p : Prime) (k : ℕ) :
      (∑ j ∈ range k, base N c p j) ≤ d.factorization p.val :=
    (h.base_budget _ p k).trans (roomy p)
  have fit (p : Prime) : ∑ j ∈ range (d.factorization p.val), y (p,j) = d.factorization p.val :=
    complete (h.base_down _ p) (space p)
  have eq (q : Query) : ⌊(N:ℝ)*c q⌋₊ ≤ y q ∧ y q ≤ max 1 ⌊(N:ℝ)*c q⌋₊ :=
    close (h.base_down _ q.1) (space q.1) _
  have divides (s : Finset Query) : cost y s ∣ d := by
    rw [←Nat.factorization_le_iff_dvd (cost_pos _ _).ne' hd.ne']
    intro l
    by_cases e : Nat.Prime l
    · exact Region.local_sum_bound s ⟨l,e⟩ (fit _) (fun _ z => eventually_empty _ _ _ z)
    · rw [Nat.factorization_eq_zero_of_not_prime _ e];exact Nat.zero_le _
  have ok : Valid (bound a b m) (room a b m) y := by
    refine ⟨fun q => (eq q).2.trans (max_le ?_ ?_), fun p _ _ k => fill_down
      (h.base_down _ p) _ k,fun s => (Nat.le_of_dvd hd (divides s)).trans small⟩
    · exact le_min (Nat.mul_pos ha (Nat.succ_pos _)) (Nat.mul_pos hb (Nat.succ_pos _))
    · apply Nat.floor_le_of_le
      have z := h.width q
      rw [← scale_rho a b m,le_div_iff₀ pos,mul_comm] at z
      exact z
  refine ⟨ok,Nat.dvd_antisymm (divides _) ?_,eq⟩
  rw [order,←Nat.factorization_le_iff_dvd hd.ne' (cost_pos _ _).ne']
  intro l
  by_cases e : Nat.Prime l
  · let p : Prime := ⟨l,e⟩
    exact (fit p).ge.trans (partial_depth ok p _)
  · rw [Nat.factorization_eq_zero_of_not_prime _ e]; exact Nat.zero_le _

end SmithEntropy.Escape
