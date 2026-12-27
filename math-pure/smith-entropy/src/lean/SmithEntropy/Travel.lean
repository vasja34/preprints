module

public import SmithEntropy.Prescribe

@[expose] public section
noncomputable section

/-! A single moving prime can absorb the unused logarithmic allowance. It may already occur in the rounded order. -/

namespace SmithEntropy.Escape

open Finset Real Layers
variable {a b N r B : ℕ} {x : Profile}
open Filter Topology
variable {c : Query → ℝ} {L : Prime → ℝ} {X : ℕ → Profile}
variable {s : ℝ} {m d : ℕ}

def overall (a b : ℕ) (X : ℕ → Profile) (m : ℕ) :=
  log (order (bound a b m) (X m)) / rank a b m

structure Triple (a b : ℕ) (c : Query → ℝ) (L : Prime → ℝ) (s : ℝ) : Prop where
  regular : Region a b c L
  lower : ∀ t : Finset Prime, ∑ p ∈ t, L p * log p.val ≤ s
  upper : s ≤ 2 * binEntropy (theta a b)

theorem base_log (ha : 0 < a) (hb : 0 < b) (h : Triple a b c L s) (m : ℕ) :
    let N := rank a b m
    log (order (bound a b m) (solve N c L)) ≤ (N:ℝ)*s := by
  let N := rank a b m
  let d := order (bound a b m) (solve N c L)
  have ok := schedule ha hb h.regular m
  change log d ≤ _
  rw [←total_log d]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.lower (support d)) (Nat.cast_nonneg N))
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  have e : d.factorization p.val = target N L p := h.regular.value N ok p
  rw [localLog,e,←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (h.regular.positive _))) (log_prime p).le

def enlarge (N d : ℕ) (s : ℝ) (p : Prime) :=
  d * p.val ^ ⌊((N:ℝ) * s - log d) / log p.val⌋₊

theorem enlarge_price (hd : 0 < d) (hN : 0 < N)
    (h : log d ≤ (N:ℝ) * s) (p : Prime) (hi : p.val ≤ 2*N) :
    s - log (2*(N:ℝ))/N ≤ log (enlarge N d s p)/N ∧
      log (enlarge N d s p)/N ≤ s := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  have l := log_prime p
  let δ := ((N:ℝ) * s - log d) / log p.val
  have u := (le_div_iff₀ l).mp (Nat.floor_le (show 0 ≤ δ from div_nonneg (sub_nonneg.mpr h) l.le))
  have v := (div_lt_iff₀ l).mp (Nat.lt_floor_add_one δ)
  have le : log p.val ≤ log (2*(N:ℝ)) :=
    log_le_log hp (by exact_mod_cast hi)
  rw [enlarge,Nat.cast_mul,Nat.cast_pow, log_mul (x:=(d:ℝ)) (by positivity) (by positivity),log_pow]
  rw [le_div_iff₀ hn,sub_mul,div_mul_cancel₀ _ hn.ne',div_le_iff₀ hn]
  unfold δ at v
  constructor <;> linarith only [u,v,le]

theorem enlarge_factors (hd : 0 < d) (N : ℕ) (s : ℝ) (p t : Prime) :
    (enlarge N d s p).factorization t.val =
    d.factorization t.val + if t = p then ⌊((N:ℝ) * s - log d) / log p.val⌋₊ else 0 := by
  rw [enlarge,Nat.factorization_mul hd.ne' (pow_ne_zero _ p.property.ne_zero),
    p.property.factorization_pow,_root_.add_apply,Finsupp.single_apply]
  simp only [Subtype.ext_iff,eq_comm]

structure Approx (a b : ℕ) (c : Query → ℝ) (L : Prime → ℝ) (s : ℝ)
    (m : ℕ) (x : Profile) : Prop where
  valid : Valid (bound a b m) (room a b m) x
  close : ∀ q, ⌊(rank a b m:ℝ) * c q⌋₊ ≤ x q ∧ x q ≤ max 1 ⌊(rank a b m:ℝ) * c q⌋₊
  valuations : ∃ p : Prime, rank a b m < p.val ∧ p.val ≤ 2 * rank a b m ∧
    ∀ t : Prime, t ≠ p → (order (bound a b m) x).factorization t.val = target (rank a b m) L t
  band : s - log (2*(rank a b m:ℝ))/rank a b m ≤ log (order (bound a b m) x)/rank a b m ∧
    log (order (bound a b m) x)/rank a b m ≤ s

theorem one_prime (ha : 0 < a) (hb : 0 < b) (h : Triple a b c L s) (m : ℕ) :
    ∃ x, Approx a b c L s m x := by
  let N := rank a b m
  let u := order (bound a b m) (solve N c L)
  have hu : 0 < u := cost_pos _ _
  have n : 0 < N := rank_pos ha m
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul N n.ne'
  let t : Prime := ⟨p,hp⟩
  let d := enlarge N u s t
  have pos : 0 < d := Nat.mul_pos hu (pow_pos hp.pos _)
  have e := enlarge_price hu n (base_log ha hb h m) t hi
  have small : d ≤ bound a b m := (scaled_cap ha hb m pos).mpr (e.2.trans h.upper)
  have val (l : Prime) : u.factorization l.val = target N L l :=
    h.regular.value _ (schedule ha hb h.regular m) l
  have f (l : Prime) : target N L l ≤ d.factorization l.val := by
    rw [enlarge_factors hu N s t l,val]
    exact Nat.le_add_right _ _
  obtain ⟨ok,eq,close⟩ := prescribe ha hb h.regular m pos small f
  refine ⟨withOrder N c d,ok,close,⟨t,lo,hi,?_⟩,?_⟩
  · intro l ne
    rw [eq,enlarge_factors hu N s t l,ite_eq_right ne,add_zero,val]
  · rw [eq];exact e

end SmithEntropy.Escape
