module

public import SmithLayers.FiveSpectrum

@[expose] public section

noncomputable section
namespace SmithLayers.Tensor
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Integral SmithLayers.Measure SmithLayers.Weighted Finset
open scoped ENNReal

open AbsoluteShtuka.Laws
set_option synthInstance.maxSize 1024
variable {D : Data} (h : Arithmetic D) (p : Nat.Primes)
  {I : Type} [Fintype I] [DecidableEq I] {n k : ℕ}

def addition (n : ℕ) (I : Type) [DecidableEq I] := pairMap (I ⊕ I) (axis n) (diagLine n)
def marksAt (n : ℕ) (D : Data) (U : D.q.M.Sub I) (k : ℕ) :=
  pairInput (Outside n) (Labels n) (graph D U 0) (graph D U (10^k))

omit h in
theorem marked_rank (a : 1 ≤ n) (U : D.q.M.Sub I) (k : ℕ) :
    dim D.q.M ((marksAt n D U k).map (intMatrixCast ℚ (addition n I))) =
      (↑(3 * Fintype.card (Labels n)) : ℝ≥0∞) * dim D.q.M U := by
  obtain ⟨_,e⟩ := (quotient_smith a).presents
  have t := rational_rank (graph D U 0) (graph D U (10^k)) (presented n) (diagonal_split n) e
  rw [graph_disjoint U (by positivity : (10:ℤ)^k ≠ 0), show dim D.q.M (⊥ : D.q.M.Sub (I ⊕ I)) = 0 from D.q.M.rel_eq_zero_of_le le_rfl,
    mul_zero, add_zero,graph_dim,graph_dim] at t
  rw [marksAt,addition,t,← add_mul,← Nat.cast_add]
  congr 2
  rw [Fintype.card_sum]
  omega

include h

theorem all_weights (a : 1 ≤ n) (U : D.q.M.Sub I) (k N : ℕ) :
    full D p (addition n I) (marksAt n D U k) =
      Measure.spectrum p (entries n) (padicValInt p.val (10^k)) * dim D.q.M U ∧
    cost D p N (addition n I) (marksAt n D U k) =
      Measure.spectrum p (entries n) (min N (padicValInt p.val (10^k))) * dim D.q.M U ∧
    ((p.val : ℤ) ∣ 10^k → gap D p (addition n I) (marksAt n D U k) =
      Measure.spectrum p (entries n) 1 * dim D.q.M U) :=
  smith_graph h p U _ (by positivity) N (presented n) (diagonal_split n) (quotient_smith a)

theorem same_reductions (v : visible p) (n : ℕ) (U : D.q.M.Sub I) (a : 0 < k) :
    D.red p (marksAt n D U k) =
      pairInput (Outside n) (Labels n) (D.red p (graph D U 0)) (D.red p (graph D U 0)) := by
  rw [marksAt,pairInput,(h.reductions p).direct,red_copies h,red_copies h,
    graph_reduced h p _ _ (ten_visible p v a)]
  rfl

theorem fixed_cost (v : visible p) (U : D.q.M.Sub I) (a : 0 < k) {N : ℕ} (b : 0 < N) :
    full D p (addition 4 I) (marksAt 4 D U k) =
      (↑(42*k + charge p) : ℝ≥0∞) * dim D.q.M U ∧
    cost D p N (addition 4 I) (marksAt 4 D U k) =
      (↑(42 * min N k + charge p) : ℝ≥0∞) * dim D.q.M U ∧
    gap D p (addition 4 I) (marksAt 4 D U k) =
      (↑(42 + charge p) : ℝ≥0∞) * dim D.q.M U := by
  obtain ⟨e,f,g⟩ := all_weights h p (n:=4) (by decide) U k N
  rw [e,f,g (ten_visible p v a),ten_pow,ite_eq_left v,at_five,at_five,at_five,
    min_eq_right (show 1 ≤ min N k by omega),min_eq_right a,min_self,mul_one,mul_one]
  exact ⟨rfl,rfl,rfl⟩

theorem other_cost (v : ¬ visible p) (U : D.q.M.Sub I) (k N : ℕ) :
    full D p (addition 4 I) (marksAt 4 D U k) = 0 ∧
    cost D p N (addition 4 I) (marksAt 4 D U k) = 0 := by
  obtain ⟨e,f,_⟩ := all_weights h p (n:=4) (by decide) U k N
  rw [e,f,ten_pow,ite_eq_right v, _root_.min_zero,at_five]
  simp

theorem fixed_log (U : D.q.M.Sub I) (a : 0 < k) :
    HasSum (Measure.weighted D (addition 4 I) (marksAt 4 D U k))
      ((dim D.q.M U).toReal * (42 * k * Real.log 10 + Real.log 250)) := by
  rw [mul_comm (dim D.q.M U).toReal]
  refine ((log_formula k a).mul_right (dim D.q.M U).toReal).congr_fun ?_
  intro p
  rw [Measure.weighted, (all_weights h p (n:=4) (by decide) U k 0).1,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_assoc]



theorem fixed_ranks (v : visible p) (U : D.q.M.Sub I) (a : 0 < k) :
    dim D.q.M ((marksAt 4 D U k).map (intMatrixCast ℚ (addition 4 I))) =
        1917 * dim D.q.M U ∧
    dim (D.special p).M ((D.red p (marksAt 4 D U k)).map
      (intMatrixCast (AlgebraicClosureZMod p) (addition 4 I))) =
        (↑(if p.val = 5 then 1872 else 1874 : ℕ) : ℝ≥0∞) * dim D.q.M U := by
  have r := marked_rank (n:=4) (by decide) U k
  rw [cut_five.1, show (3:ℕ)*639 = 1917 by decide,Nat.cast_ofNat] at r
  have b := gap_balance h p (addition 4 I) (marksAt 4 D U k)
  rw [r,(fixed_cost h p v U a (show 0 < 1 by decide)).2.2] at b
  refine ⟨r, (ENNReal.add_right_inj (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (42 + charge p))
    (dim_finite D.q.M U))).mp ?_⟩
  rw [b,← add_mul,← Nat.cast_add]
  have e : 42 + charge p + (if p.val = 5 then 1872 else 1874 : ℕ) = 1917 := by
    unfold charge
    unfold visible at v
    split_ifs <;> omega
  rw [e,Nat.cast_ofNat]

theorem repeated_five (U : D.q.M.Sub I) :
    full D p (amp I (total 4)) (copies _ U) = charge p * dim D.q.M U ∧
    full D p (amp I (cut 4 plain)) (copies _ U) = charge p * dim D.q.M U ∧
    HasSum (Measure.weighted D (amp I (total 4)) (copies _ U))
      ((dim D.q.M U).toReal * Real.log 250) := by
  classical
  have e := log_index h U (ambient_smith (n:=4) (by decide))
  rw [sum_five.2,Nat.cast_ofNat] at e
  rw [full_from_diagonal h p U (ambient_smith (n:=4) (by decide)),
    full_from_diagonal h p U (cut_smith (n:=4) (by decide)),sum_five.2,
    cut_five.2.2.2.2.2,charge_valuation]
  exact ⟨rfl,rfl,e⟩

theorem full_unit (v : visible p) (a : 0 < k) :
    full D p (addition 4 Unit) (marksAt 4 D ⊤ k) = ↑(42*k + charge p) := by
  rw [(fixed_cost h p v ⊤ a (show 0 < 1 by decide)).1,top_mass h,Fintype.card_unit,
    Nat.cast_one,mul_one]

theorem displayed_costs :
    full D five (addition 4 Unit) (marksAt 4 D ⊤ 1) = 45 ∧
    full D two (addition 4 Unit) (marksAt 4 D ⊤ 1) = 43 ∧
    full D five (addition 4 Unit) (marksAt 4 D ⊤ 3) = 129 ∧
    full D two (addition 4 Unit) (marksAt 4 D ⊤ 3) = 127 := by
  rw [full_unit h five (by decide) (by decide), full_unit h two (by decide) (by decide),
    full_unit h five (by decide) (by decide), full_unit h two (by decide) (by decide)]
  norm_num [charge,five,two]


end SmithLayers.Tensor
