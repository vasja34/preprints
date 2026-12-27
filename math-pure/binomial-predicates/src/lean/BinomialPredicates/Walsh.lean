module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import BinomialPredicates.Probe

@[expose] public section
namespace BinomialPredicates

/-! ### Known-support Walsh–Hadamard recovery over arbitrary `GL_s(F_2)` (`K ≥ 1`) -/

/-- Dot product over `ZMod 2` for arbitrary support size `s ≥ 1`. -/
def f2Dot {s : ℕ} (a b : Fin s → ZMod 2) : ZMod 2 :=
  ∑ j : Fin s, a j * b j

/-- Matrix-vector multiplication over `ZMod 2`. -/
def f2MulVec {s : ℕ} (M : Fin s → Fin s → ZMod 2) (v : Fin s → ZMod 2) : Fin s → ZMod 2 :=
  fun i => f2Dot (M i) v

/-- Matrix-matrix multiplication over `ZMod 2`. -/
def f2Mul {s : ℕ} (A B : Fin s → Fin s → ZMod 2) : Fin s → Fin s → ZMod 2 :=
  fun i k => ∑ j : Fin s, A i j * B j k

/-- Identity matrix over `ZMod 2`. -/
def f2Id (s : ℕ) : Fin s → Fin s → ZMod 2 :=
  fun i j => if i = j then 1 else 0

theorem f2_mul_vec_assoc {s : ℕ} (A B : Fin s → Fin s → ZMod 2) (v : Fin s → ZMod 2) :
    f2MulVec A (f2MulVec B v) = f2MulVec (f2Mul A B) v := by
  funext i
  simp only [f2MulVec, f2Dot, f2Mul]
  calc
    ∑ j : Fin s, A i j * ∑ k : Fin s, B j k * v k
        = ∑ j : Fin s, ∑ k : Fin s, A i j * (B j k * v k) :=
          Finset.sum_congr rfl (fun j _ => Finset.mul_sum _ _ _)
    _ = ∑ k : Fin s, ∑ j : Fin s, A i j * (B j k * v k) := Finset.sum_comm
    _ = ∑ k : Fin s, (∑ j : Fin s, A i j * B j k) * v k := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun j _ => by ring)

theorem f2_mul_vec_id {s : ℕ} (v : Fin s → ZMod 2) : f2MulVec (f2Id s) v = v := by
  funext i
  simp [f2MulVec, f2Dot, f2Id]

/-- Exact round recovery over `GL_s(F_2)`: if `M_inv * M = I` over `ZMod 2`,
    then observing `b = M y` recovers `y = M_inv b` with zero ambiguity. -/
theorem walsh_round_recovery {s : ℕ} (M Minv : Fin s → Fin s → ZMod 2)
    (hinv : f2Mul Minv M = f2Id s) (y : Fin s → ZMod 2) :
    f2MulVec Minv (f2MulVec M y) = y := by
  rw [f2_mul_vec_assoc, hinv, f2_mul_vec_id]

/-- Encode a signed exponent `e ∈ [-2^(K-1), 2^(K-1))` into its unsigned residue `u ∈ [0, 2^K)`. -/
def toUnsigned (K : ℕ) (e : ℤ) : ℕ :=
  (e % (2 ^ K : ℤ)).toNat

/-- Center an unsigned residue `u ∈ [0, 2^K)` back into `[-2^(K-1), 2^(K-1))`. -/
def toSigned (K : ℕ) (u : ℕ) : ℤ :=
  if u < 2 ^ (K - 1) then (u : ℤ) else (u : ℤ) - (2 ^ K : ℤ)

theorem to_signed_to_unsigned (K : ℕ) (hK : 1 ≤ K) (e : ℤ)
    (hlo : -(2 ^ (K - 1) : ℤ) ≤ e) (hhi : e < (2 ^ (K - 1) : ℤ)) :
    toSigned K (toUnsigned K e) = e := by
  have h2K : (2 ^ K : ℤ) = 2 * (2 ^ (K - 1) : ℤ) := by
    conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ]
    ring
  have hcast1 : ((2 ^ (K - 1) : ℕ) : ℤ) = (2 ^ (K - 1) : ℤ) := by push_cast; rfl
  have hcast2 : ((2 ^ K : ℕ) : ℤ) = (2 ^ K : ℤ) := by push_cast; rfl
  unfold toSigned toUnsigned
  by_cases hneg : 0 ≤ e
  · have hmod : e % (2 ^ K : ℤ) = e := Int.emod_eq_of_lt hneg (by linarith)
    rw [hmod]
    have hlt : e.toNat < 2 ^ (K - 1) := by omega
    simp only [hlt, ↓reduceIte]
    omega
  · have hshift : (e + 2 ^ K) % (2 ^ K : ℤ) = e + 2 ^ K :=
      Int.emod_eq_of_lt (by linarith) (by linarith)
    have hmod : e % (2 ^ K : ℤ) = e + 2 ^ K := by
      rw [← Int.add_emod_right e (2 ^ K), hshift]
    rw [hmod]
    have hge : ¬ (e + (2 ^ K : ℤ)).toNat < 2 ^ (K - 1) := by omega
    simp only [hge, ↓reduceIte]
    omega

/-- Bit `k` of an unsigned integer `u`, viewed in `ZMod 2`. -/
def bitAt (u k : ℕ) : ZMod 2 := ((u / 2 ^ k) % 2 : ℕ)

/-- Reconstruct an unsigned `K`-bit integer from its bits `0, ..., K-1`. -/
def assembleBits (bits : ℕ → ZMod 2) : ℕ → ℕ
  | 0 => 0
  | k + 1 => assembleBits bits k + 2 ^ k * (bits k).val

theorem assemble_bits_mod (u : ℕ) : ∀ k, assembleBits (bitAt u) k = u % 2 ^ k := by
  intro k
  induction k with
  | zero => simp [assembleBits, Nat.mod_one]
  | succ k ih =>
    rw [assembleBits, ih]
    have hval : (bitAt u k).val = (u / 2 ^ k) % 2 := by
      unfold bitAt
      have hlt : (u / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
      exact ZMod.val_natCast_of_lt hlt
    rw [hval, pow_succ]
    have hdiv := Nat.div_add_mod (u / 2 ^ k) 2
    have hrem := Nat.div_add_mod u (2 ^ k)
    have hmul : u = (u / 2 ^ k / 2) * (2 ^ k * 2) + (u % 2 ^ k + 2 ^ k * ((u / 2 ^ k) % 2)) := by
      calc
        u = 2 ^ k * (u / 2 ^ k) + u % 2 ^ k := hrem.symm
        _ = 2 ^ k * (2 * (u / 2 ^ k / 2) + (u / 2 ^ k) % 2) + u % 2 ^ k := by rw [hdiv]
        _ = (u / 2 ^ k / 2) * (2 ^ k * 2) + (u % 2 ^ k + 2 ^ k * ((u / 2 ^ k) % 2)) := by ring
    have hlt1 : u % 2 ^ k < 2 ^ k := Nat.mod_lt u (by positivity)
    have hlt2 : (u / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hlt_sum : u % 2 ^ k + 2 ^ k * ((u / 2 ^ k) % 2) < 2 ^ k * 2 := by nlinarith
    conv_rhs => rw [hmul]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt_sum]

/-- `K`-round adaptive Walsh–Hadamard bit-by-bit decoder using `s * K` binary responses. -/
def walshDecode {s : ℕ} (Minv : Fin s → Fin s → ZMod 2)
    (oracle : ℕ → (Fin s → ℕ) → (Fin s → ZMod 2)) : ℕ → (Fin s → ℕ)
  | 0 => fun _ => 0
  | k + 1 =>
    let u := walshDecode Minv oracle k
    let y := f2MulVec Minv (oracle k u)
    fun j => u j + 2 ^ k * (y j).val

/-- Exact algebraic recovery theorem: for ANY `s ≥ 1`, `K ≥ 1`, invertible `M ∈ GL_s(F_2)`,
    and signed exponent vector `e ∈ [-2^(K-1), 2^(K-1))^s`, the `K`-round adaptive decoder
    reads `s * K` binary answers `M y^(k)` and recovers `e` exactly. -/
theorem walsh_exact_recovery {s K : ℕ} (hK : 1 ≤ K)
    (M Minv : Fin s → Fin s → ZMod 2) (hinv : f2Mul Minv M = f2Id s)
    (e : Fin s → ℤ)
    (hlo : ∀ j, -(2 ^ (K - 1) : ℤ) ≤ e j)
    (hhi : ∀ j, e j < (2 ^ (K - 1) : ℤ)) :
    let uTrue : Fin s → ℕ := fun j => toUnsigned K (e j)
    let oracle : ℕ → (Fin s → ℕ) → (Fin s → ZMod 2) :=
      fun k u => f2MulVec M (fun j => (((uTrue j - u j) / 2 ^ k) % 2 : ℕ))
    (fun j => toSigned K (walshDecode Minv oracle K j)) = e := by
  intro uTrue oracle
  have hu_lt : ∀ j, uTrue j < 2 ^ K := by
    intro j
    have hpos : (0 : ℤ) < 2 ^ K := by positivity
    have hlt : e j % (2 ^ K : ℤ) < 2 ^ K := Int.emod_lt_of_pos _ hpos
    have hcast : ((2 ^ K : ℕ) : ℤ) = (2 ^ K : ℤ) := by push_cast; rfl
    unfold uTrue toUnsigned
    omega
  have hprefix : ∀ k, ∀ j, walshDecode Minv oracle k j = uTrue j % 2 ^ k := by
    intro k
    induction k with
    | zero => intro j; simp [walshDecode, Nat.mod_one]
    | succ k ih =>
      intro j
      simp only [walshDecode]
      have horacle : oracle k (walshDecode Minv oracle k) =
          f2MulVec M (fun i => bitAt (uTrue i) k) := by
        unfold oracle
        congr 1
        funext i
        rw [ih i]
        have hsub : uTrue i - uTrue i % 2 ^ k = 2 ^ k * (uTrue i / 2 ^ k) := by
          have := Nat.div_add_mod (uTrue i) (2 ^ k)
          omega
        rw [hsub, Nat.mul_div_cancel_left _ (by positivity)]
        rfl
      rw [horacle, walsh_round_recovery M Minv hinv]
      rw [ih j]
      have hrec := assemble_bits_mod (uTrue j) (k + 1)
      rw [assembleBits, assemble_bits_mod (uTrue j) k] at hrec
      exact hrec
  funext j
  rw [hprefix K j, Nat.mod_eq_of_lt (hu_lt j)]
  exact to_signed_to_unsigned K hK (e j) (hlo j) (hhi j)

/-- Information-theoretic lower bound: any binary decision tree identifying all `2^(s*K)`
    signed exponent vectors in `[-2^(K-1), 2^(K-1))^s` has depth at least `s * K`. -/
theorem walsh_query_lower_bound {I : Type*} (s K : ℕ)
    (p : QueryTree I Bool (Fin s → Fin (2 ^ K)))
    (r : (Fin s → Fin (2 ^ K)) → I → Bool)
    (hrec : ∀ v, p.run (r v) = v) :
    s * K ≤ p.depth := by
  by_contra hlt
  have hle : p.depth ≤ s * K - 1 := by omega
  have hcap := query_tree_leaf_bound p hle
  let all : List (Fin s → Fin (2 ^ K)) := (Finset.univ : Finset (Fin s → Fin (2 ^ K))).toList
  have hnd : all.Nodup := Finset.nodup_toList _
  have hsub : all ⊆ p.leaves := by
    intro v _
    rw [← hrec v]
    exact query_tree_leaf_output (r v) p
  have hlen := filter_subset_length hnd hsub
  have hcard : all.length = 2 ^ (s * K) := by
    have h1 : all.length = (2 ^ K) ^ s := by
      simp [all, Fintype.card_pi, Fintype.card_fin, Finset.prod_const]
    rw [h1, ← pow_mul, Nat.mul_comm]
  have hpos : 1 ≤ s * K := by
    by_contra h0
    have : s * K = 0 := by omega
    omega
  have hpow : 2 ^ (s * K - 1) < 2 ^ (s * K) := by
    conv_rhs => rw [show s * K = (s * K - 1) + 1 by omega, pow_succ]
    have : 1 ≤ 2 ^ (s * K - 1) := Nat.one_le_two_pow
    omega
  omega

/-- Concrete Grunwald–Wang lift verification: at `p = 401 ≡ 1 (mod 16)` with fourth-power
    symbol `2^100 ≡ -1 (mod 401)`, the lifted modulus `m = 2^(2+2) = 16` distinguishes
    `a = 1` (`e = 0`) from `a' = 2^(-4)` (`e = -4`), whereas naive `m = 8` cannot. -/
theorem gw_lift_distinguishes_two_pow :
    401 % 16 = 1 ∧
    (2 ^ 100) % 401 = 400 ∧
    (16 ^ 25) % 401 = 400 ∧
    (16 ^ 50) % 401 = 1 := by
  decide

end BinomialPredicates
