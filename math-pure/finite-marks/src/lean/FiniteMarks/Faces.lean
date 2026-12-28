module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace FiniteMarks

open Set

abbrev Cube := ℕ → unitInterval

def face (i : ℕ) (x : Cube) : ℝ := 2 * (x i : ℝ) - 1

def valid (u : ℕ → Cube → ℝ) : Prop :=
  ∀ i, Continuous (u i) ∧ ∀ x : Cube,
    ((x i : ℝ) = 0 → u i x = -1) ∧ ((x i : ℝ) = 1 → u i x = 1)

def simultaneous (u : ℕ → Cube → ℝ) (m n : ℕ) (x : Cube) :=
  ∀ i : ℕ, m ≤ i → i < n → u i x = 0

def essential (K : Set Cube) (m : ℕ) : Prop :=
  ∀ n, m ≤ n → ∀ u, valid u → ∃ x ∈ K, simultaneous u m n x

def tailFull (K : Set Cube) (m : ℕ) : Prop :=
  ∀ y : Cube, ∃ x ∈ K, ∀ i, m ≤ i → x i = y i

def finiteLight (x : Cube) : Prop := ∃ m : ℕ, ∀ i, m ≤ i → (x i : ℝ) = 0

theorem standard_faces : valid face := by
  intro i
  constructor
  · unfold face
    fun_prop
  · intro x
    unfold face
    constructor <;> intro h <;> rw [h] <;> norm_num

theorem essential_nonempty {K : Set Cube} {m : ℕ} (hk : essential K m) :
    K.Nonempty := by
  obtain ⟨x,mem,_⟩ := hk m le_rfl face standard_faces
  exact ⟨x,mem⟩

def squeeze (y : Cube) (n : ℕ) (i : ℕ) (x : Cube) : ℝ :=
  max (-1) (min 1 (face i x + ((n:ℝ)+1) * ((x i : ℝ) - (y i : ℝ))))

theorem squeeze_valid (y : Cube) (n : ℕ) : valid (squeeze y n) := by
  intro i
  constructor
  · unfold squeeze face
    fun_prop
  intro x
  unfold squeeze face
  have h := (y i).property
  change 0 ≤ (y i : ℝ) ∧ (y i : ℝ) ≤ 1 at h
  constructor
  · intro a
    rw [a]
    apply max_eq_left
    exact (min_le_right ..).trans (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h.1])
  · intro a
    rw [a, min_eq_left (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr h.2)])]
    norm_num

def box (K : Set Cube) (y : Cube) (m n : ℕ) : Set Cube :=
  K ∩ {x | ∀ i, m ≤ i → i < m+n →
    |(x i : ℝ) - (y i : ℝ)| * ((n:ℝ)+1) ≤ 1}

theorem box_closed {K : Set Cube} (hK : IsClosed K) (y : Cube) (m n : ℕ) :
    IsClosed (box K y m n) := by
  apply hK.inter
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const

theorem box_smaller (K : Set Cube) (y : Cube) (m n : ℕ) :
    box K y m (n+1) ⊆ box K y m n := by
  rintro x ⟨a,b⟩
  refine ⟨a,fun i hi hj => ?_⟩
  have t := b i hi (by omega)
  push_cast at t
  linarith [abs_nonneg ((x i : ℝ) - (y i : ℝ))]

theorem box_member {K : Set Cube} {m : ℕ} (hk : essential K m) (y : Cube) (n : ℕ) :
    (box K y m n).Nonempty := by
  obtain ⟨x,mem,zeros⟩ := hk (m+n) (by omega) _ (squeeze_valid y n)
  refine ⟨x,mem,fun i lo hi => ?_⟩
  have t := zeros i lo hi
  unfold squeeze face at t
  have h := (x i).property
  change 0 ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ 1 at h
  rcases max_choice (-1:ℝ) (min 1 (2 * (x i : ℝ) - 1 + ((n:ℝ)+1) *
    ((x i : ℝ) - (y i : ℝ)))) with u|u
  · linarith
  rw [u] at t
  rcases min_choice (1:ℝ) (2 * (x i : ℝ) - 1 + ((n:ℝ)+1) *
    ((x i : ℝ) - (y i : ℝ))) with v|v
  · linarith
  rw [v] at t
  rw [← abs_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity), ←abs_mul, abs_le]
  constructor <;> linarith

theorem projection {K : Set Cube} {m : ℕ} (hc : IsCompact K) (hk : essential K m) :
    tailFull K m := by
  intro y
  have cl := box_closed hc.isClosed y m
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (box K y m) (box_smaller K y m) (box_member hk y) (cl 0).isCompact cl
  rw [Set.mem_iInter] at hx
  refine ⟨x,(hx 0).1,?_⟩
  intro i hi
  apply Subtype.ext
  by_contra ne
  let t := |(x i : ℝ) - (y i : ℝ)|
  have pos : 0 < t := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨k,hk'⟩ := exists_nat_gt (1/t)
  have a := (div_lt_iff₀ pos).mp hk'
  have b := (hx (k+i+1)).2 i hi (by omega)
  change t * ((↑(k+i+1):ℝ)+1) ≤ 1 at b
  push_cast at b
  nlinarith [mul_nonneg pos.le (Nat.cast_nonneg (α := ℝ) i)]

theorem opposite_answers {K : Set Cube} {m : ℕ} (h : tailFull K m) :
    (∃ x ∈ K, finiteLight x) ∧ ∃ y ∈ K, ¬finiteLight y := by
  obtain ⟨x,xk,x0⟩ := h (fun _ => ⟨0,by norm_num [unitInterval]⟩)
  obtain ⟨y,yk,y1⟩ := h (fun _ => ⟨1,by norm_num [unitInterval]⟩)
  refine ⟨⟨x,xk,m,fun i hi => ?_⟩,⟨y,yk,?_⟩⟩
  · rw [x0 i hi]
  rintro ⟨n,hn⟩
  have c := hn (m+n) (by omega)
  rw [y1 (m+n) (by omega)] at c
  exact one_ne_zero c

def finiteFixedPoint : Prop :=
  ∀ n : ℕ, ∀ F : (Fin n → unitInterval) → (Fin n → unitInterval),
    Continuous F → ∃ x, F x = x

def confine (a : ℝ) : unitInterval :=
  ⟨max 0 (min 1 a), le_max_left .., max_le (by norm_num) (min_le_left ..)⟩

theorem fixed_interior {a b : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1) (p : a = 0 → b = -1)
    (q : a = 1 → b = 1) (eq : (confine (a-b) : ℝ) = a) : b = 0 := by
  change max 0 (min 1 (a-b)) = a at eq
  rcases le_total (a-b) 0 with h|h
  · have z : a = 0 := eq.symm.trans (max_eq_left ((min_le_right ..).trans h))
    linarith [p z]
  rw [max_eq_right (le_min (by norm_num) h)] at eq
  rcases le_total 1 (a-b) with e|e
  · rw [min_eq_left e] at eq
    linarith [q eq.symm]
  rw [min_eq_right e] at eq
  linarith

def embedBox {n : ℕ} (v : Fin n → unitInterval) (i : ℕ) : unitInterval :=
  if h : i < n then v ⟨i,h⟩ else ⟨0, by norm_num [unitInterval]⟩

theorem cube_start (brouwer : finiteFixedPoint) : essential univ 0 := by
  intro n _ u hu
  have ins : Continuous (@embedBox n) := by
    apply continuous_pi
    intro i
    by_cases hi : i < n
    · simpa [embedBox,hi] using
        (continuous_apply (⟨i,hi⟩:Fin n) : Continuous (fun v : Fin n → unitInterval => v ⟨i,hi⟩))
    simp only [embedBox,hi, dite_eq_right,not_false_eq_true]
    exact continuous_const
  let F := fun v : Fin n → unitInterval => fun i : Fin n =>
    confine ((v i : ℝ) - u i.val (embedBox v))
  have hf : Continuous F := by
    apply continuous_pi
    intro i
    have a := (hu i.val).1.comp ins
    unfold F confine
    apply Continuous.subtype_mk
    exact continuous_const.max (continuous_const.min
      ((continuous_subtypeVal.comp (continuous_apply i)).sub a))
  obtain ⟨x,hx⟩ := brouwer n F hf
  refine ⟨embedBox x,mem_univ _,?_⟩
  intro i _ hi
  have t := congrArg (fun z : unitInterval => (z:ℝ)) (congrFun hx ⟨i,hi⟩)
  have lo := ((hu i).2 (embedBox x)).1
  have up := ((hu i).2 (embedBox x)).2
  have a : embedBox x i = x ⟨i,hi⟩ := dite_eq_left hi
  rw [a] at lo up
  exact fixed_interior (x ⟨i,hi⟩).property.1 (x ⟨i,hi⟩).property.2 lo up t
end FiniteMarks
