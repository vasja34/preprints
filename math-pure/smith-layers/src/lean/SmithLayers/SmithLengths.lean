module

public import SmithLayers.GraphSpectrum
public import SmithLayers.Smith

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

omit [DecidableEq B] [DecidableEq W] in
theorem spectrum_rename (e : B ≃ W) (n : ℕ) : spectrum p (q ∘ e) n = spectrum p q n :=
  e.sum_comp fun b => if q b = 0 then n else min n (padicValInt p.val (q b))

omit [DecidableEq B] [DecidableEq W] in
theorem count_rename (e : B ≃ W) (q : W → ℤ) (P : ℤ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i => P ((q ∘ e) i))).card =
      (Finset.univ.filter (fun i => P (q i))).card := by
  rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones (Finset.univ.filter (fun i => P (q i))),
    Finset.sum_filter, Finset.sum_filter]
  exact e.sum_comp fun i => if P (q i) then 1 else 0

include h

omit [DecidableEq E] in
theorem smith_repeated {G : Matrix E B ℤ} (S : D.q.M.Sub I)
    (g : Smith G q) (n : ℕ) :
    full D p (amp I G) (copies B S) = (↑(∑ i, padicValInt p.val (q i)) : ℝ≥0∞) * dim D.q.M S ∧
    cost D p n (amp I G) (copies B S) =
      (↑(∑ i, min n (padicValInt p.val (q i))) : ℝ≥0∞) * dim D.q.M S ∧
    gap D p (amp I G) (copies B S) =
      (Finset.univ.filter (fun i => 0 < padicValInt p.val (q i))).card * dim D.q.M S := by
  obtain ⟨e,a⟩ := g.presents
  rw [repeated_full h p S a, repeated_cost h p S a, repeated_gap h p S a,
    count_rename e q (fun z => 0 < padicValInt p.val z)]
  simp only [Function.comp_apply, e.sum_comp (fun i => padicValInt p.val (q i)),
    e.sum_comp (fun i => min n (padicValInt p.val (q i))),and_self]

/-- The finite formula starting with the usual rectangular Smith form.
The column label set W may differ from B. -/
theorem smith_pair (S T : D.q.M.Sub I) (n : ℕ)
    (j : QuotientRows J π) (k : Retracts K) (g : Smith (π * K) q) :
    cost D p n (pairMap I J K) (pairInput A B S T) =
      (∑ i with q i ≠ 0, profile D p S T (min n (padicValInt p.val (q i)))) +
      (↑(Fintype.card B - (intMatrixCast ℚ (π * K)).rank) : ℝ≥0∞) *
        (profile D p S T n - n * dim D.q.M (S ⊓ T)) := by
  obtain ⟨e,a⟩ := g.presents
  rw [split_sum h p S T n j k a, show (∑ b, slot D p S T n ((q ∘ e) b)) = ∑ i,
    slot D p S T n (q i) from e.sum_comp (fun i => slot D p S T n (q i)), slots,
    rational_count g.1.reform,Fintype.card_congr e]

theorem smith_pair_gap (S T : D.q.M.Sub I)
    (j : QuotientRows J π) (k : Retracts K) (g : Smith (π * K) q) :
    gap D p (pairMap I J K) (pairInput A B S T) + zeros q * dim D.q.M (S ⊓ T) =
      drops p q * dim (D.special p).M (D.red p S ⊓ D.red p T) := by
  obtain ⟨e,a⟩ := g.presents
  have t := two_marks_gap h p S T j k a
  rw [zeros, drops, count_rename e q (· = 0), count_rename e q ((p.val : ℤ) ∣ ·)] at t
  exact t

theorem smith_graph (U : D.q.M.Sub I) (a : ℤ) (nz : a ≠ 0) (n : ℕ)
    (j : QuotientRows J π) (k : Retracts K) (g : Smith (π * K) q) :
    let H := pairMap (I ⊕ I) J K
    let R := pairInput A B (graph D U 0) (graph D U a)
    full D p H R = spectrum p q (padicValInt p.val a) * dim D.q.M U ∧
    cost D p n H R = spectrum p q (min n (padicValInt p.val a)) * dim D.q.M U ∧
    ((p.val : ℤ) ∣ a → gap D p H R = spectrum p q 1 * dim D.q.M U) := by
  obtain ⟨e,t⟩ := g.presents
  dsimp only
  rw [graph_full h p U a nz j k t,graph_pair h p U a nz n j k t,
    spectrum_rename, spectrum_rename]
  refine ⟨rfl,rfl,fun d => ?_⟩
  rw [graph_gap h p U a nz d j k t, ← first_drop, spectrum_rename]

end SmithLayers.Measure
