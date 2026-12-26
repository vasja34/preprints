module

public import SmithLayers.KernelMaximum
public import SmithLayers.Hidden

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

include h

omit [DecidableEq B] [DecidableEq I] in
theorem cost_one (M : Matrix B I ℤ) (S : D.q.M.Sub I) :
    cost D p 1 M S = gap D p M S := by
  have a := balance h p M S 1
  rw [← Observer.first h p,Nat.cast_one,one_mul] at a
  exact (ENNReal.add_left_inj (show Observer.reading D p M S ≠ ∞ from dim_finite _ _)).mp
    (a.trans (gap_balance h p M S).symm)

theorem simultaneously (U : D.q.M.Sub I) (N : ℕ) (j : QuotientRows J π) (k : Retracts K) :
    let S := graph D U 0
    let T := graph D U ((p.val:ℤ)^(N+1))
    Fibre D p U S T ∧ ∀ n ≤ N, IsGreatest (attainable D p U J K n)
      (cost D p n (pairMap (I ⊕ I) J K) (pairInput A B S T)) := by
  intro S T
  refine ⟨in_fibre h p U N,?_⟩
  obtain ⟨q,g⟩ := smith_exists (π*K)
  intro n e
  unfold S T
  rw [(smith_graph h p U _ (prime_nonzero p _) n j k g).2.1,prime_order,
    min_eq_left (e.trans (Nat.le_succ N))]
  exact maximum h p U n j k g

theorem finite_unbounded (U : D.q.M.Sub I) (pos : 0 < dim D.q.M U)
    (j : QuotientRows J π) (k : Retracts K) :
    (∀ b : ℝ≥0∞, b ≠ ∞ → ∃ x ∈ attainedFull D p U J K, b < x ∧ x ≠ ∞) ↔
      (intMatrixCast ℚ (π*K)).rank < Fintype.card B := by
  obtain ⟨q,g⟩ := smith_exists (π*K)
  have f := missing g
  constructor
  · intro t
    by_contra r
    obtain ⟨x,a,b,_⟩ := t _ (dim_times U (∑ i, padicValInt p.val (q i)))
    exact b.not_ge ((full_maximum h p U j k g (by omega)).2 a)
  intro r b finite
  obtain ⟨n,e⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top finite pos.ne')
  refine ⟨_,⟨_,_,in_fibre h p U n,rfl⟩,?_⟩
  rw [graph_probe h p U _ j k g]
  refine ⟨(ENNReal.div_lt_iff (Or.inl pos.ne') (Or.inl (dim_finite _ _))).mp
    (lt_of_lt_of_le e (Nat.cast_le.mpr ?_)),dim_times _ _⟩
  rw [spectrum_zero]
  have a := Nat.mul_le_mul_right (n+1) (show 1 ≤ zeros q by omega)
  omega

omit h [DecidableEq W] in
theorem maxima_tail (q : W → ℤ) (m : ℕ) (a : ∀ i, padicValInt p.val (q i) ≤ m) :
    spectrum p q (m+1) = spectrum p q m + zeros q := by
  rw [as_mass,as_mass]
  exact tail _ _ _ _ fun i _ => a i

omit h [DecidableEq E] in
theorem unit_slots (g : Smith (π*K) q) :
    (Finset.univ.filter (fun i => ¬(p.val:ℤ) ∣ q i)).card + spectrum p q 1 =
      Fintype.card B := by
  rw [first_drop,drops,add_comm,Finset.card_filter_add_card_filter_not,Finset.card_univ]
  exact g.1.reform.card.symm

theorem normalized (U : D.q.M.Sub I) (pos : 0 < dim D.q.M U)
    (j : QuotientRows J π) (k : Retracts K)
    (n : ℕ) {z : ℝ≥0∞} (a : IsGreatest (attainable D p U J K n) z) :
    z / dim D.q.M U = (logged p (π*K) n : ℝ≥0∞) := by
  rw [a.unique (maximum_kernel h p _ _ j k), ENNReal.mul_div_cancel_right pos.ne'
    (dim_finite _ _)]

end SmithLayers.Measure
