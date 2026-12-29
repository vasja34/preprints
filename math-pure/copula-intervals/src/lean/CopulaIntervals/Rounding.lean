module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/- Every table is read only on the indicated square. The row coordinate increases downwards. -/
namespace Prefix
abbrev Grid (R : Type) := ℕ → ℕ → R

def RealCopula (n : ℕ) (f : Grid ℝ) : Prop :=
  (∀ i, i ≤ n → f 0 i = 0 ∧ f i 0 = 0 ∧ f i n = i ∧ f n i = i) ∧
  (∀ i j k l, i ≤ j → j ≤ n → k ≤ l → l ≤ n → f i l + f j k ≤ f i k + f j l)

def Step (a b : ℤ) : Prop := a ≤ b ∧ b ≤ a+1

def Endpoints (n : ℕ) (a b : Grid ℤ) : Prop :=
  (∀ i, i ≤ n → a 0 i = 0 ∧ a i 0 = 0 ∧ a i n = i ∧ a n i = i ∧
                 b 0 i = 0 ∧ b i 0 = 0 ∧ b i n = i ∧ b n i = i) ∧
  (∀ i j, i ≤ n → j ≤ n → Step (a i j) (b i j)) ∧
  (∀ i j, i < n → j ≤ n → Step (a i j) (a (i+1) j) ∧ Step (b i j) (b (i+1) j) ∧
                           Step (a j i) (a j (i+1)) ∧ Step (b j i) (b j (i+1))) ∧
  (∀ i j k l, i ≤ j → j ≤ n → k ≤ l → l ≤ n →
    a i l + a j k ≤ b i k + a j l ∧ a i l + a j k ≤ a i k + b j l ∧
    b i l + a j k ≤ b i k + b j l ∧ a i l + b j k ≤ b i k + b j l)

def Within (n : ℕ) (a b : Grid ℤ) (f : Grid ℝ) : Prop :=
  ∀ i j, i ≤ n → j ≤ n → (a i j : ℝ) ≤ f i j ∧ f i j ≤ (b i j : ℝ)

theorem round_step {x y : ℝ} (h : x ≤ y) (k : y ≤ x+1) :
    Step ⌊x⌋ ⌊y⌋ ∧ Step ⌈x⌉ ⌈y⌉ := by
  exact ⟨⟨Int.floor_mono h, (Int.floor_mono k).trans_eq (Int.floor_add_one x)⟩,
         ⟨Int.ceil_mono h, (Int.ceil_mono k).trans_eq (Int.ceil_add_one x)⟩⟩

theorem round_rectangle {a b c d : ℝ} (h : c+d ≤ a+b) :
    ⌊c⌋ + ⌊d⌋ ≤ ⌈a⌉ + ⌊b⌋ ∧ ⌊c⌋ + ⌊d⌋ ≤ ⌊a⌋ + ⌈b⌉ ∧
    ⌈c⌉ + ⌊d⌋ ≤ ⌈a⌉ + ⌈b⌉ ∧ ⌊c⌋ + ⌈d⌉ ≤ ⌈a⌉ + ⌈b⌉ := by
  have discrete (x y : ℤ) (s : (x : ℝ) < (y : ℝ)+1) : x ≤ y := by
    have t : x < y+1 := by exact_mod_cast s
    omega
  have ca := Int.le_ceil a
  have cb := Int.le_ceil b
  have fc := Int.floor_le c
  have fd := Int.floor_le d
  refine ⟨discrete _ _ ?_, discrete _ _ ?_, discrete _ _ ?_, discrete _ _ ?_⟩
  · push_cast
    linarith [Int.lt_floor_add_one b]
  · push_cast
    linarith [Int.lt_floor_add_one a]
  · push_cast
    linarith [Int.ceil_lt_add_one c]
  · push_cast
    linarith [Int.ceil_lt_add_one d]

/-- A grid with nonnegative rectangle volumes and unit margins has bounded increments. -/
theorem unit_step {n : ℕ} {f : Grid ℝ} (hf : RealCopula n f)
    (i j : ℕ) (hi : i < n) (hj : j ≤ n) :
    (f i j ≤ f (i+1) j ∧ f (i+1) j ≤ f i j + 1) ∧
    (f j i ≤ f j (i+1) ∧ f j (i+1) ≤ f j i + 1) := by
  obtain ⟨a,b,c,d⟩ := hf.1 i (by omega)
  obtain ⟨e,g,h,k⟩ := hf.1 (i+1) hi
  push_cast at h k
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith [hf.2 i (i+1) 0 j (by omega) hi (by omega) hj]
  · linarith [hf.2 i (i+1) j n (by omega) hi hj le_rfl]
  · linarith [hf.2 0 j i (i+1) (by omega) hj (by omega) hi]
  · linarith [hf.2 j n i (i+1) hj le_rfl (by omega) hi]

theorem inward {n : ℕ} {a b : Grid ℤ} {f : Grid ℝ} (hf : RealCopula n f)
    (h : Within n a b f) :
    Endpoints n (fun i j => ⌊f i j⌋) (fun i j => ⌈f i j⌉) ∧
    Within n (fun i j => ⌊f i j⌋) (fun i j => ⌈f i j⌉) f ∧
    (∀ i j, i ≤ n → j ≤ n → a i j ≤ ⌊f i j⌋ ∧ ⌈f i j⌉ ≤ b i j) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    obtain ⟨x,y,z,w⟩ := hf.1 i hi
    simp [x,y,z,w]
  · intro i j _ _
    exact ⟨Int.floor_le_ceil _, Int.ceil_le_floor_add_one _⟩
  · intro i j hi hj
    obtain ⟨⟨u,v⟩,⟨x,y⟩⟩ := unit_step hf i j hi hj
    exact ⟨(round_step u v).1, (round_step u v).2, round_step x y⟩
  · intro i j k l u v x y
    exact round_rectangle (hf.2 i j k l u v x y)
  · intro i j _ _
    exact ⟨Int.floor_le _, Int.le_ceil _⟩
  · intro i j hi hj
    exact ⟨Int.le_floor.mpr (h i j hi hj).1, Int.ceil_le.mpr (h i j hi hj).2⟩

theorem rounding {n : ℕ} {f : Grid ℝ} (hf : RealCopula n f) :
    Endpoints n (fun i j => ⌊f i j⌋) (fun i j => ⌈f i j⌉) ∧
    Within n (fun i j => ⌊f i j⌋) (fun i j => ⌈f i j⌉) f := by
  have bound : Within n (fun i j => ⌊f i j⌋) (fun i j => ⌈f i j⌉) f :=
    fun _ _ _ _ => ⟨Int.floor_le _, Int.le_ceil _⟩
  exact ⟨(inward hf bound).1,bound⟩

end Prefix
