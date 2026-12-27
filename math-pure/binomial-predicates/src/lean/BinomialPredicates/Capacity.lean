module
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace BinomialPredicates

/-! ### Part 1: Discrete sensitivity-matrix capacity relaxation (exact `m * T ≤ d * B`) -/

def listMass {I : Type} : List I → (I → ℕ) → ℕ
  | [], _ => 0
  | i :: is, f => f i + listMass is f

theorem list_mass_add {I : Type} (is : List I) (f g : I → ℕ) :
    listMass is (fun i => f i + g i) = listMass is f + listMass is g := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [listMass, ih]; omega

theorem list_mass_const {I : Type} (is : List I) (b : ℕ) :
    listMass is (fun _ => b) = is.length * b := by
  induction is with
  | nil => simp [listMass]
  | cons i is ih => simp only [listMass, ih, List.length_cons, Nat.succ_mul]; omega

theorem list_mass_append {I : Type} (a b : List I) (f : I → ℕ) :
    listMass (a ++ b) f = listMass a f + listMass b f := by
  induction a with
  | nil => simp [listMass]
  | cons i is ih => simp [listMass, ih, Nat.add_assoc]

theorem list_mass_le {I : Type} (is : List I) (f g : I → ℕ) (h : ∀ i ∈ is, f i ≤ g i) :
    listMass is f ≤ listMass is g := by
  induction is with
  | nil => exact le_rfl
  | cons i is ih =>
    exact Nat.add_le_add (h i (by simp)) (ih (fun k hk => h k (by simp [hk])))

theorem list_mass_subset {J : Type} {small big : List J} (f : J → ℕ)
    (hn : small.Nodup) (hs : small ⊆ big) : listMass small f ≤ listMass big f := by
  induction small generalizing big with
  | nil => exact Nat.zero_le _
  | cons j js ih =>
    obtain ⟨left, right, rfl⟩ := List.mem_iff_append.mp (hs (by simp : j ∈ j :: js))
    obtain ⟨hj, hjs⟩ := List.nodup_cons.mp hn
    have sub : js ⊆ left ++ right := by
      intro k hk
      have h := hs (by simp [hk] : k ∈ j :: js)
      have ne : k ≠ j := by intro eq; subst k; exact hj hk
      simpa [ne] using h
    have h := ih hjs sub
    rw [list_mass_append] at h
    rw [list_mass_append]
    simp only [listMass]
    omega

theorem list_mass_transpose {I J : Type} (rows : List I) (cols : List J) (w : I → J → ℕ) :
    listMass cols (fun j => listMass rows (fun i => w i j)) =
      listMass rows (fun i => listMass cols (w i)) := by
  induction rows with
  | nil => simp [listMass, list_mass_const]
  | cons i is ih =>
    simp only [listMass]
    rw [list_mass_add cols (w i) (fun j => listMass is (fun k => w k j)), ih]

def signedResponse {I : Type} : List I → (I → ℤ) → (I → ℤ) → ℤ
  | [], _, _ => 0
  | i :: is, a, z => a i * z i + signedResponse is a z

theorem signed_response_le {I : Type} {rows : List I} {D : ℕ} {a z : I → ℤ} {v : I → ℕ}
    (ha : ∀ i ∈ rows, (a i).natAbs ≤ D)
    (hz : ∀ i ∈ rows, (z i).natAbs ≤ v i) :
    (signedResponse rows a z).natAbs ≤ D * listMass rows v := by
  induction rows with
  | nil => simp [listMass, signedResponse]
  | cons i is ih =>
    rw [signedResponse, listMass, Nat.mul_add]
    apply le_trans (Int.natAbs_add_le _ _)
    apply Nat.add_le_add
    · rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (ha i (by simp)) (hz i (by simp))
    · exact ih (fun k hk => ha k (by simp [hk])) (fun k hk => hz k (by simp [hk]))

def MatrixReach {I : Type} (rows : List I) (v : I → ℕ) (T : ℕ) : Prop :=
  ∃ (D : ℕ) (a z : I → ℤ), 0 < D ∧
    (∀ i ∈ rows, (a i).natAbs ≤ D) ∧
    (∀ i ∈ rows, (z i).natAbs ≤ v i) ∧
    D * T ≤ (signedResponse rows a z).natAbs

theorem matrix_reach_le {I : Type} {rows : List I} {v : I → ℕ} {T : ℕ}
    (h : MatrixReach rows v T) : T ≤ listMass rows v := by
  obtain ⟨D, a, z, hd, ha, hz, ht⟩ := h
  exact Nat.le_of_mul_le_mul_left (le_trans ht (signed_response_le ha hz)) hd

theorem signed_response_align {I : Type} (rows : List I) (v : I → ℕ) :
    signedResponse rows (fun _ => 1) (fun i => (v i : ℤ)) = (listMass rows v : ℤ) := by
  induction rows with
  | nil => rfl
  | cons i is ih => simp [signedResponse, listMass, ih]

theorem matrix_reach_iff {I : Type} (rows : List I) (v : I → ℕ) (T : ℕ) :
    MatrixReach rows v T ↔ T ≤ listMass rows v := by
  constructor
  · exact matrix_reach_le
  intro ht
  refine ⟨1, fun _ => 1, fun i => (v i : ℤ), Nat.zero_lt_one, ?_, ?_, ?_⟩
  · intro i _; exact le_rfl
  · intro i _; simp
  · rw [signed_response_align, Int.natAbs_natCast, Nat.one_mul]; exact ht

theorem matrix_weighted_bound {I J : Type} {rows : List I} {cols selected : List J}
    {w : I → J → ℕ} {B : I → ℕ} {T : J → ℕ}
    (hn : selected.Nodup) (hs : selected ⊆ cols)
    (hb : ∀ i ∈ rows, listMass cols (w i) ≤ B i)
    (ht : ∀ j ∈ selected, MatrixReach rows (fun i => w i j) (T j)) :
    listMass selected T ≤ listMass rows B := by
  calc
    listMass selected T ≤ listMass selected (fun j => listMass rows (fun i => w i j)) :=
      list_mass_le _ _ _ (fun j hj => matrix_reach_le (ht j hj))
    _ = listMass rows (fun i => listMass selected (w i)) := list_mass_transpose _ _ w
    _ ≤ listMass rows B :=
      list_mass_le _ _ _ (fun i hi => le_trans (list_mass_subset _ hn hs) (hb i hi))

theorem matrix_uniform_bound {I J : Type} {rows : List I} {cols selected : List J}
    {w : I → J → ℕ} {B T : ℕ} (hn : selected.Nodup) (hs : selected ⊆ cols)
    (hb : ∀ i ∈ rows, listMass cols (w i) ≤ B)
    (ht : ∀ j ∈ selected, MatrixReach rows (fun i => w i j) T) :
    selected.length * T ≤ rows.length * B := by
  rw [← list_mass_const, ← list_mass_const]
  exact matrix_weighted_bound (B := fun _ => B) (T := fun _ => T) hn hs hb ht

def intervalTaken (b i x : ℕ) : ℕ := min b (x - i * b)

def intervalOverlap (B T i j : ℕ) : ℕ :=
  intervalTaken B i ((j + 1) * T) - intervalTaken B i (j * T)

theorem interval_overlap_symm (B T i j : ℕ) :
    intervalOverlap B T i j = intervalOverlap T B j i := by
  simp only [intervalOverlap, intervalTaken, Nat.succ_mul]
  omega

theorem interval_row_total (B T i m : ℕ) :
    listMass (List.range m) (intervalOverlap B T i) = intervalTaken B i (m * T) := by
  induction m with
  | zero => simp [listMass, intervalTaken]
  | succ m ih =>
    rw [List.range_succ, list_mass_append, ih, listMass, listMass]
    simp only [intervalOverlap, intervalTaken, Nat.succ_mul]
    omega

theorem interval_col_total (B T j d : ℕ) :
    listMass (List.range d) (fun i => intervalOverlap B T i j) = intervalTaken T j (d * B) := by
  have eq : (fun i => intervalOverlap B T i j) = intervalOverlap T B j :=
    funext (fun i => interval_overlap_symm B T i j)
  rw [eq, interval_row_total]

/-- Exact feasibility criterion in the free nonnegative sensitivity-matrix relaxation. -/
theorem matrix_capacity_sharp (d m B T : ℕ) :
    (∃ w : ℕ → ℕ → ℕ,
      (∀ i ∈ List.range d, listMass (List.range m) (w i) ≤ B) ∧
      (∀ j ∈ List.range m, MatrixReach (List.range d) (fun i => w i j) T)) ↔
    m * T ≤ d * B := by
  constructor
  · rintro ⟨w, hb, ht⟩
    have h := matrix_uniform_bound (selected := List.range m) (List.nodup_range) (fun _ hj => hj) hb ht
    rw [List.length_range, List.length_range] at h
    exact h
  · intro h
    refine ⟨intervalOverlap B T, ?_, ?_⟩
    · intro i _; rw [interval_row_total, intervalTaken]; exact Nat.min_le_left _ _
    · intro j hj
      have h1 := Nat.mul_le_mul_right T (show j + 1 ≤ m from List.mem_range.mp hj)
      rw [Nat.succ_mul] at h1
      rw [matrix_reach_iff, interval_col_total, intervalTaken]
      omega

/-! ### Part 2: Genuine linear-algebraic rank obstruction separating geometry (`1/2`) from matrix (`2/3`) -/

/-- Any `n × n` rational matrix with row `ℓ₁`-norms `≤ 1` and diagonal entries `> 1/2`
    is strictly row diagonally dominant, hence has trivial right kernel (full rank `n`). -/
theorem row_diag_dom_kernel_trivial {n : ℕ} (M : Fin n → Fin n → ℚ)
    (hrow : ∀ i, ∑ j : Fin n, |M i j| ≤ 1)
    (hdiag : ∀ i, (1 : ℚ) / 2 < |M i i|)
    (x : Fin n → ℚ) (hx : ∀ i, ∑ j : Fin n, M i j * x j = 0) :
    ∀ j, x j = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨j0, hj0⟩ := hne
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j0, Finset.mem_univ j0⟩
  obtain ⟨i, _, himax⟩ := Finset.exists_max_image Finset.univ (fun k => |x k|) hnonempty
  have hpos : 0 < |x i| := lt_of_lt_of_le (abs_pos.mpr hj0) (himax j0 (Finset.mem_univ j0))
  have hsplit : ∑ j : Fin n, M i j * x j =
      M i i * x i + ∑ j ∈ Finset.univ.erase i, M i j * x j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have heq : M i i * x i = - ∑ j ∈ Finset.univ.erase i, M i j * x j := by
    linarith [hx i]
  have hoff_sum : ∑ j ∈ Finset.univ.erase i, |M i j| ≤ 1 - |M i i| := by
    have hsum := hrow i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
    linarith
  have hdom : ∑ j ∈ Finset.univ.erase i, |M i j| < |M i i| := by
    linarith [hdiag i]
  have habs : |M i i| * |x i| ≤ (∑ j ∈ Finset.univ.erase i, |M i j|) * |x i| := by
    calc
      |M i i| * |x i| = |M i i * x i| := (abs_mul _ _).symm
      _ = |- ∑ j ∈ Finset.univ.erase i, M i j * x j| := by rw [heq]
      _ = |∑ j ∈ Finset.univ.erase i, M i j * x j| := abs_neg _
      _ ≤ ∑ j ∈ Finset.univ.erase i, |M i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.univ.erase i, |M i j| * |x j| := by
            refine Finset.sum_congr rfl (fun j _ => abs_mul _ _)
      _ ≤ ∑ j ∈ Finset.univ.erase i, |M i j| * |x i| := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            exact mul_le_mul_of_nonneg_left (himax j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase i, |M i j|) * |x i| := (Finset.sum_mul _ _ _).symm
  have hstrict : (∑ j ∈ Finset.univ.erase i, |M i j|) * |x i| < |M i i| * |x i| :=
    mul_lt_mul_of_pos_right hdom hpos
  linarith

/-- Any `M` whose rows lie in the span of `2` vectors `(u, v)` on `Fin 3` has a nontrivial
    right kernel (cannot be strictly diagonally dominant); hence NO 2-dimensional linear
    receiver space can exceed visibility `1/2` on 3 disjoint branches, whereas the discrete
    matrix relaxation reaches `2/3`. -/
theorem rank_two_has_nontrivial_kernel (u v : Fin 3 → ℚ) :
    ∃ x : Fin 3 → ℚ, (∃ j, x j ≠ 0) ∧
      (∑ j : Fin 3, u j * x j = 0) ∧ (∑ j : Fin 3, v j * x j = 0) := by
  let x : Fin 3 → ℚ := fun j =>
    match j with
    | ⟨0, _⟩ => u 1 * v 2 - u 2 * v 1
    | ⟨1, _⟩ => u 2 * v 0 - u 0 * v 2
    | ⟨2, _⟩ => u 0 * v 1 - u 1 * v 0
  by_cases hx : ∃ j, x j ≠ 0
  · refine ⟨x, hx, ?_, ?_⟩ <;> { simp [Fin.sum_univ_three, x]; ring }
  · push Not at hx
    have hx0 : u 1 * v 2 - u 2 * v 1 = 0 := hx 0
    have hx1 : u 2 * v 0 - u 0 * v 2 = 0 := hx 1
    have hx2 : u 0 * v 1 - u 1 * v 0 = 0 := hx 2
    by_cases hu0 : u 0 ≠ 0
    · refine ⟨fun j => match j with | ⟨0, _⟩ => -u 1 | ⟨1, _⟩ => u 0 | ⟨2, _⟩ => 0,
        ⟨1, hu0⟩, ?_, ?_⟩
      · simp [Fin.sum_univ_three]; ring
      · simp [Fin.sum_univ_three]; linarith
    · push Not at hu0
      by_cases hv0 : v 0 ≠ 0
      · refine ⟨fun j => match j with | ⟨0, _⟩ => -v 1 | ⟨1, _⟩ => v 0 | ⟨2, _⟩ => 0,
          ⟨1, hv0⟩, ?_, ?_⟩
        · simpa [Fin.sum_univ_three, hu0] using hx2
        · simp [Fin.sum_univ_three]; ring
      · push Not at hv0
        refine ⟨fun j => match j with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0,
          ⟨0, by decide⟩, ?_, ?_⟩
        · simp [Fin.sum_univ_three, hu0]
        · simp [Fin.sum_univ_three, hv0]

/-- Genuine linear-algebraic separation at `(M = 3, d = 2)`: no 2-dimensional span of
    branch vectors can exceed `1/2` simultaneously on 3 disjoint branches, whereas the
    discrete sensitivity matrix attains `2/3` (`2 * 3 = 3 * 2`). -/
theorem packing_gap_three_two :
    (∀ u v : Fin 3 → ℚ, ∀ c1 c2 : Fin 3 → ℚ,
      let M : Fin 3 → Fin 3 → ℚ := fun i j => c1 i * u j + c2 i * v j
      (∀ i, ∑ j : Fin 3, |M i j| ≤ 1) →
      ¬ (∀ i, (1 : ℚ) / 2 < |M i i|)) ∧
    (∃ w : ℕ → ℕ → ℕ,
      (∀ i ∈ List.range 2, listMass (List.range 3) (w i) ≤ 3) ∧
      (∀ j ∈ List.range 3, MatrixReach (List.range 2) (fun i => w i j) 2)) := by
  constructor
  · intro u v c1 c2 M hrow hdiag
    obtain ⟨x, ⟨j0, hj0⟩, hux, hvx⟩ := rank_two_has_nontrivial_kernel u v
    have hMx : ∀ i, ∑ j : Fin 3, M i j * x j = 0 := by
      intro i
      have : ∑ j : Fin 3, (c1 i * u j + c2 i * v j) * x j =
          c1 i * (∑ j : Fin 3, u j * x j) + c2 i * (∑ j : Fin 3, v j * x j) := by
        simp [Fin.sum_univ_three]; ring
      rw [show (∑ j : Fin 3, M i j * x j) = ∑ j : Fin 3, (c1 i * u j + c2 i * v j) * x j from rfl,
        this, hux, hvx]
      ring
    exact hj0 (row_diag_dom_kernel_trivial M hrow hdiag x hMx j0)
  · exact (matrix_capacity_sharp 2 3 3 2).mpr (by decide)

/-! ### Part 3: Discrete bounded-variation path bound (`∑_j max_t |c_{t,j}| ≤ 1 + V / 2`) -/

/-- For any single scalar sequence `f : Fin (T + 1) → ℚ`,
    `2 * max_t |f t| ≤ |f 0| + |f T| + ∑_{t < T} |f(t+1) - f(t)|`. -/
theorem scalar_max_le_variation (T : ℕ) (f : Fin (T + 1) → ℚ) :
    ∀ k : Fin (T + 1),
      2 * |f k| ≤ |f 0| + |f ⟨T, Nat.lt_succ_self T⟩| +
        ∑ t : Fin T, |f t.succ - f t.castSucc| := by
  have hprefix : ∀ (m : ℕ) (hm : m ≤ T),
      |f ⟨m, Nat.lt_succ_of_le hm⟩| ≤ |f 0| +
        ∑ t ∈ Finset.univ.filter (fun t : Fin T => t.1 < m), |f t.succ - f t.castSucc| := by
    intro m hm
    induction m with
    | zero =>
      simp
    | succ m ih =>
      have hm' : m ≤ T := by omega
      have hih := ih hm'
      have hstep : |f ⟨m + 1, Nat.lt_succ_of_le hm⟩| ≤
          |f ⟨m, Nat.lt_succ_of_le hm'⟩| +
          |f ⟨m + 1, Nat.lt_succ_of_le hm⟩ - f ⟨m, Nat.lt_succ_of_le hm'⟩| := by
        have := abs_add_le (f ⟨m, Nat.lt_succ_of_le hm'⟩)
          (f ⟨m + 1, Nat.lt_succ_of_le hm⟩ - f ⟨m, Nat.lt_succ_of_le hm'⟩)
        simpa using this
      let tm : Fin T := ⟨m, by omega⟩
      have hfilt : Finset.univ.filter (fun t : Fin T => t.1 < m + 1) =
          insert tm (Finset.univ.filter (fun t : Fin T => t.1 < m)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, tm]
        omega
      have hnotmem : tm ∉ Finset.univ.filter (fun t : Fin T => t.1 < m) := by simp [tm]
      rw [hfilt, Finset.sum_insert hnotmem]
      have htm : |f tm.succ - f tm.castSucc| =
          |f ⟨m + 1, Nat.lt_succ_of_le hm⟩ - f ⟨m, Nat.lt_succ_of_le hm'⟩| := rfl
      linarith
  have hsuffix : ∀ (m : ℕ) (hm : m ≤ T),
      |f ⟨m, Nat.lt_succ_of_le hm⟩| ≤ |f ⟨T, Nat.lt_succ_self T⟩| +
        ∑ t ∈ Finset.univ.filter (fun t : Fin T => m ≤ t.1), |f t.succ - f t.castSucc| := by
    intro m hm
    have hdown : ∀ (d : ℕ) (hd : d ≤ T),
        |f ⟨T - d, by omega⟩| ≤ |f ⟨T, Nat.lt_succ_self T⟩| +
          ∑ t ∈ Finset.univ.filter (fun t : Fin T => T - d ≤ t.1), |f t.succ - f t.castSucc| := by
      intro d hd
      induction d with
      | zero =>
        simp only [Nat.sub_zero]
        have hnn : 0 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin T => T ≤ t.1),
            |f t.succ - f t.castSucc| :=
          Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        linarith
      | succ d ih =>
        have hd' : d ≤ T := by omega
        have hih := ih hd'
        have hstep : |f ⟨T - (d + 1), by omega⟩| ≤
            |f ⟨T - d, by omega⟩| +
            |f ⟨T - d, by omega⟩ - f ⟨T - (d + 1), by omega⟩| := by
          have := abs_sub_le (f ⟨T - (d + 1), by omega⟩) (f ⟨T - d, by omega⟩) 0
          rw [sub_zero, sub_zero, abs_sub_comm] at this
          linarith
        let td : Fin T := ⟨T - (d + 1), by omega⟩
        have hfilt : Finset.univ.filter (fun t : Fin T => T - (d + 1) ≤ t.1) =
            insert td (Finset.univ.filter (fun t : Fin T => T - d ≤ t.1)) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, td]
          omega
        have hnotmem : td ∉ Finset.univ.filter (fun t : Fin T => T - d ≤ t.1) := by
          simp [td]; omega
        rw [hfilt, Finset.sum_insert hnotmem]
        have htd : td.succ = ⟨T - d, by omega⟩ := by
          ext; simp [td]; omega
        have htd0 : td.castSucc = ⟨T - (d + 1), by omega⟩ := by
          ext; simp [td]
        rw [htd, htd0]
        linarith
    have hrew : T - (T - m) = m := by omega
    have hres := hdown (T - m) (by omega)
    simpa [hrew] using hres
  intro k
  have hk : k.1 ≤ T := Nat.le_of_lt_succ k.2
  have h1 := hprefix k.1 hk
  have h2 := hsuffix k.1 hk
  have hdisj : Disjoint
      (Finset.univ.filter (fun t : Fin T => t.1 < k.1))
      (Finset.univ.filter (fun t : Fin T => k.1 ≤ t.1)) := by
    rw [Finset.disjoint_filter]
    intro t _ hlt hge; omega
  have hunion :
      (Finset.univ.filter (fun t : Fin T => t.1 < k.1)) ∪
      (Finset.univ.filter (fun t : Fin T => k.1 ≤ t.1)) = Finset.univ := by
    ext t; simp; omega
  have hpart :
      (∑ t ∈ Finset.univ.filter (fun t : Fin T => t.1 < k.1), |f t.succ - f t.castSucc|) +
      (∑ t ∈ Finset.univ.filter (fun t : Fin T => k.1 ≤ t.1), |f t.succ - f t.castSucc|) =
      ∑ t : Fin T, |f t.succ - f t.castSucc| := by
    rw [← Finset.sum_union hdisj, hunion]
  have hk_eq : (⟨k.1, Nat.lt_succ_of_le hk⟩ : Fin (T + 1)) = k := Fin.ext rfl
  rw [hk_eq] at h1 h2
  linarith

/-- Discrete bounded-variation capacity theorem: on any nonempty grid `0..T` of `M`-branch
    profiles with endpoint `ℓ₁`-norms `≤ 1` and total `ℓ₁`-variation `V`,
    `∑_j |c_{τ(j), j}| ≤ 1 + V / 2` for every choice of branch-wise peak times `τ : Fin M → Fin (T + 1)`. -/
theorem discrete_variation_bound {M T : ℕ} (c : Fin (T + 1) → Fin M → ℚ)
    (h0 : ∑ j : Fin M, |c 0 j| ≤ 1)
    (hT : ∑ j : Fin M, |c ⟨T, Nat.lt_succ_self T⟩ j| ≤ 1)
    (τ : Fin M → Fin (T + 1)) :
    ∑ j : Fin M, |c (τ j) j| ≤
      1 + (∑ t : Fin T, ∑ j : Fin M, |c t.succ j - c t.castSucc j|) / 2 := by
  have hsum :
      ∑ j : Fin M, (2 * |c (τ j) j|) ≤
        ∑ j : Fin M, (|c 0 j| + |c ⟨T, Nat.lt_succ_self T⟩ j| +
          ∑ t : Fin T, |c t.succ j - c t.castSucc j|) :=
    Finset.sum_le_sum (fun j _ => scalar_max_le_variation T (fun t => c t j) (τ j))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm] at hsum
  linarith

end BinomialPredicates
