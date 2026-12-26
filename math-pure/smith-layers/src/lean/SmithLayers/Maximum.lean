module

public import SmithLayers.Global
public import SmithLayers.Counterexample
public import SmithLayers.Profile

@[expose] public section

noncomputable section
namespace SmithLayers.Measure
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open scoped ENNReal

open SmithLayers.Integral
variable {D : Data} (h : Arithmetic D) (p : Nat.Primes) {A B C E I W : Type}
  [Fintype A] [Fintype B] [Fintype C] [Fintype E] [Fintype I] [Fintype W]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq I] [DecidableEq W]
  {J : Matrix E A ℤ} {K : Matrix E B ℤ} {π : Matrix C E ℤ} {q : W → ℤ}

/-- Fix both masses, zero rational intersection, and one common reduction
before maximizing. No transversality in the residue space is required. -/
def Fibre (D : Data) (p : Nat.Primes) (U : D.q.M.Sub I) (S T : D.q.M.Sub (I ⊕ I)) :=
  dim D.q.M S = dim D.q.M U ∧ dim D.q.M T = dim D.q.M U ∧ S ⊓ T = ⊥ ∧
  D.red p S = D.red p (graph D U 0) ∧ D.red p T = D.red p (graph D U 0)

def attainable (D : Data) (p : Nat.Primes) (U : D.q.M.Sub I)
    (J : Matrix E A ℤ) (K : Matrix E B ℤ) (n : ℕ) : Set ℝ≥0∞ :=
  {x | ∃ S T, Fibre D p U S T ∧
    cost D p n (pairMap (I ⊕ I) J K) (pairInput A B S T) = x}

omit [DecidableEq I] in
theorem slot_bound (S T : D.q.M.Sub I) (n : ℕ) (b : ℤ) :
    slot D p S T n b ≤
      (↑(if b = 0 then n else min n (padicValInt p.val b)) : ℝ≥0∞) * dim D.q.M T := by
  simp only [slot,profile]
  split
  · exact le_trans tsub_le_self tsub_le_self
  exact tsub_le_self

include h

theorem universal_bound (S T : D.q.M.Sub I) (n : ℕ)
    (j : QuotientRows J π) (k : Retracts K) (g : Smith (π*K) q) :
    cost D p n (pairMap I J K) (pairInput A B S T) ≤ spectrum p q n * dim D.q.M T := by
  obtain ⟨e,t⟩ := g.presents
  rw [split_sum h p S T n j k t,← spectrum_rename p e,spectrum,Nat.cast_sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => slot_bound p S T n _

theorem in_fibre (U : D.q.M.Sub I) (n : ℕ) :
    Fibre D p U (graph D U 0) (graph D U ((p.val : ℤ)^(n+1))) :=
  ⟨graph_dim _ _, graph_dim _ _, graph_disjoint U (prime_nonzero p _), rfl,
    graph_reduced h p U _ (dvd_pow_self _ (by omega))⟩

theorem maximum (U : D.q.M.Sub I) (n : ℕ)
    (j : QuotientRows J π) (k : Retracts K) (g : Smith (π*K) q) :
    IsGreatest (attainable D p U J K n) (spectrum p q n * dim D.q.M U) := by
  constructor
  · refine ⟨_,_,in_fibre h p U n,?_⟩
    rw [(smith_graph h p U _ (prime_nonzero p _) n j k g).2.1,
      prime_order, min_eq_left (Nat.le_succ n)]
  rintro _ ⟨S,T,f,rfl⟩
  exact (universal_bound h p S T n j k g).trans_eq (congrArg _ f.2.1)

theorem graph_probe (U : D.q.M.Sub I) (n : ℕ)
    (j : QuotientRows J π) (k : Retracts K) (g : Smith (π*K) q) :
    full D p (pairMap (I ⊕ I) J K)
      (pairInput A B (graph D U 0) (graph D U ((p.val : ℤ)^n))) =
      spectrum p q n * dim D.q.M U := by
  rw [(smith_graph h p U _ (prime_nonzero p n) n j k g).1,prime_order]

omit h [DecidableEq W] in
theorem as_mass (q : W → ℤ) (n : ℕ) :
    spectrum p q n = mass (zeros q) (fun i => padicValInt p.val (q i)) Finset.univ n :=
  spectrum_zero _ _ _



omit h [DecidableEq W] in
theorem missing {G : Matrix C B ℤ} (g : Smith G q) :
    (intMatrixCast ℚ G).rank + zeros q = Fintype.card B := by
  classical
  have a := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => q i ≠ 0)
  simp only [not_not,Finset.card_univ] at a
  obtain ⟨e,_⟩ := g.presents
  rw [Fintype.card_congr e, g.rational,Fintype.card_subtype]
  exact a

theorem no_zero_bound (S T : D.q.M.Sub I) (j : QuotientRows J π) (k : Retracts K)
    (g : Smith (π*K) q) (z : zeros q = 0) :
    full D p (pairMap I J K) (pairInput A B S T) ≤
      (↑(∑ i, padicValInt p.val (q i)) : ℝ≥0∞) * dim D.q.M T := by
  rw [full_limit h]
  apply iSup_le
  intro n
  refine (universal_bound h p S T n j k g).trans (mul_le_mul_left (Nat.cast_le.mpr ?_) _)
  rw [spectrum_zero,z,zero_mul,zero_add]
  exact Finset.sum_le_sum fun i _ => min_le_right _ _

def attainedFull (D : Data) (p : Nat.Primes) (U : D.q.M.Sub I)
    (J : Matrix E A ℤ) (K : Matrix E B ℤ) : Set ℝ≥0∞ :=
  {x | ∃ S T, Fibre D p U S T ∧
    full D p (pairMap (I ⊕ I) J K) (pairInput A B S T) = x}

theorem full_maximum (U : D.q.M.Sub I) (j : QuotientRows J π) (k : Retracts K)
    (g : Smith (π*K) q) (z : zeros q = 0) :
    IsGreatest (attainedFull D p U J K)
      ((↑(∑ i, padicValInt p.val (q i)) : ℝ≥0∞) * dim D.q.M U) := by
  constructor
  · let n := Finset.univ.sup (fun i => padicValInt p.val (q i))
    refine ⟨_,_,in_fibre h p U n,?_⟩
    rw [graph_probe h p U _ j k g, spectrum_zero, z, zero_mul, zero_add]
    have b (i) : padicValInt p.val (q i) ≤ n+1 :=
      le_trans (Finset.le_sup (f:=fun i => padicValInt p.val (q i)) (Finset.mem_univ i))
        (Nat.le_succ _)
    simp only [min_eq_right (b _)]
  rintro _ ⟨S,T,f,rfl⟩
  exact (no_zero_bound h p S T j k g z).trans_eq (congrArg _ f.2.1)

/-- Unboundedness already occurs for graphs of a single unary full input.
No variation of the external map or the residue pair is needed. -/
theorem unbounded_iff (j : QuotientRows J π) (k : Retracts K) (g : Smith (π*K) q) :
    (∀ m : ℕ, ∃ x ∈ attainedFull D p (⊤ : D.q.M.Sub Unit) J K, (↑m : ℝ≥0∞) < x) ↔
      (intMatrixCast ℚ (π*K)).rank < Fintype.card B := by
  have b := missing g
  constructor
  · intro e
    by_contra le
    have z : zeros q = 0 := by omega
    obtain ⟨x,a,t⟩ := e (∑ i, padicValInt p.val (q i))
    have c := (full_maximum h p (⊤ : D.q.M.Sub Unit) j k g z).2 a
    rw [top_mass h,Fintype.card_unit,Nat.cast_one,mul_one] at c
    exact t.not_ge c
  intro le m
  refine ⟨_,⟨_,_,in_fibre h p ⊤ m,rfl⟩,?_⟩
  rw [graph_probe h p _ _ j k g,top_mass h,Fintype.card_unit,Nat.cast_one,
    mul_one,Nat.cast_lt,spectrum_zero]
  have r : 1 * (m+1) ≤ zeros q * (m+1) := Nat.mul_le_mul_right _ (by omega)
  omega

omit h [DecidableEq W] in
theorem frequency_of_maxima (q : W → ℤ) (k : ℕ) :
    spectrum p q (k+1) + spectrum p q (k+1) =
      spectrum p q k + spectrum p q (k+2) +
        (Finset.univ.filter (fun i => padicValInt p.val (q i) = k+1)).card :=
  by simp only [as_mass,frequency]


end SmithLayers.Measure
