module

public import SmithLayers.FibreCount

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

/-- The finite kernel of the specified quotient matrix computes the sharp
attainable length. Neither Smith bases nor any extra hypothesis on C are
needed in the statement. -/
def logged (p : Nat.Primes) (G : Matrix C B ℤ) (n : ℕ) :=
  Nat.log p.val (Nat.card (Solutions G (ZMod (p.val^n))))

omit [DecidableEq W] [DecidableEq B] in
theorem logged_eq {G : Matrix C B ℤ} (n : ℕ) (g : Smith G q) :
    logged p G n = spectrum p q n := by
  classical
  rw [logged,modular_count g,Nat.log_pow p.2.one_lt]

include h

theorem maximum_kernel (U : D.q.M.Sub I) (n : ℕ) (j : QuotientRows J π) (k : Retracts K) :
    IsGreatest (attainable D p U J K n)
      ((logged p (π*K) n : ℝ≥0∞) * dim D.q.M U) := by
  obtain ⟨_,a⟩ := smith_exists (π*K)
  rw [logged_eq p n a]
  exact maximum h p U n j k a

theorem unbounded_rank (j : QuotientRows J π) (k : Retracts K) :
    (∀ m : ℕ, ∃ x ∈ attainedFull D p (⊤ : D.q.M.Sub Unit) J K, (↑m : ℝ≥0∞) < x) ↔
      (intMatrixCast ℚ (π*K)).rank < Fintype.card B := by
  obtain ⟨_,a⟩ := smith_exists (π*K)
  exact unbounded_iff h p j k a

theorem common_gap (U : D.q.M.Sub I) {S T : D.q.M.Sub (I ⊕ I)} (f : Fibre D p U S T)
    (j : QuotientRows J π) (k : Retracts K) :
    gap D p (pairMap (I ⊕ I) J K) (pairInput A B S T) =
      (logged p (π*K) 1 : ℝ≥0∞) * dim D.q.M U := by
  obtain ⟨q,a⟩ := smith_exists (π*K)
  have e := smith_pair_gap h p S T j k a
  rw [f.2.2.1, show dim D.q.M (⊥ : D.q.M.Sub (I ⊕ I)) = 0 from D.q.M.rel_eq_zero_of_le le_rfl,
    mul_zero,add_zero,f.2.2.2.1,f.2.2.2.2,inf_idem,reduction_dim h,graph_dim] at e
  rw [e,logged_eq p 1 a,first_drop]

theorem read_off (j : QuotientRows J π) (k : Retracts K) (g : Smith (π*K) q)
    (m : ℕ → ℝ≥0∞)
    (a : ∀ n, IsGreatest (attainable D p (⊤ : D.q.M.Sub Unit) J K n) (m n)) (i : ℕ) :
    m (i+1) + m (i+1) = m i + m (i+2) +
      (↑(Finset.univ.filter (fun x => padicValInt p.val (q x) = i+1)).card : ℝ≥0∞) := by
  have e (n) : m n = spectrum p q n := by
    have t := (a n).unique (maximum h p _ _ j k g)
    rw [top_mass h, Fintype.card_unit,Nat.cast_one,mul_one] at t
    exact t
  simp only [e,← Nat.cast_add,frequency_of_maxima]


end SmithLayers.Measure
