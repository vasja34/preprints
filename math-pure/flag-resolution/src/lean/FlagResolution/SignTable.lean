module

public import FlagResolution.Least

/-! # Data specifying all labeled observations at three cuts -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window

inductive Sign
  | low
  | mid
  | high
  deriving DecidableEq, Fintype

def pt (h : ℝ) : Sign → ℝ
  | .low => -h
  | .mid => 0
  | .high => h

def axis (u : ℝ) : Sign → ℝ
  | .low => 1/2+u
  | .mid => 1/2
  | .high => 1/2-u

def both (u : ℝ) : Sign → Sign → ℝ
  | .low,.low => 2*u
  | .mid,.low | .low,.mid => u
  | _,_ => 0

structure Data where
  rise : ℝ
  allLow : ℝ
  ma : ℝ
  mb : ℝ
  mc : ℝ

def Data.three (D : Data) : Sign → Sign → Sign → ℝ
  | .low,.low,.low => D.allLow
  | .low,.mid,.low => D.ma
  | .low,.low,.mid => D.mb
  | .mid,.low,.low => D.mc
  | _,_,_ => 0

structure Displays (h : ℝ) (R : Query → ℝ) (D : Data) : Prop where
  A : ∀ i, R (.A (pt h i)) = axis D.rise i
  B : ∀ i, R (.B (pt h i)) = axis D.rise i
  C : ∀ i, R (.C (pt h i)) = axis D.rise i
  AB : ∀ i j, R (.AB (pt h i) (pt h j)) = both D.rise i j
  CA : ∀ i j, R (.CA (pt h i) (pt h j)) = both D.rise i j
  CB : ∀ i j, R (.CB (pt h i) (pt h j)) = both D.rise i j
  T : ∀ i j k, R (.T (pt h i) (pt h j) (pt h k)) = D.three i j k

theorem pt_mem (h : ℝ) (i : Sign) : pt h i ∈ window h := by
  cases i <;> simp [pt,window]

theorem to_pt {a h : ℝ} (e : a ∈ window h) : ∃ i : Sign, a = pt h i := by
  rcases e with rfl | rfl | rfl
  · exact ⟨.low,rfl⟩
  · exact ⟨.mid,rfl⟩
  · exact ⟨.high,rfl⟩

theorem Displays.eq_on {h : ℝ} {D : Data} {R F : Query → ℝ} (r : Displays h R D)
    (s : Displays h F D) {q : Query} (e : q.onSet (window h)) : R q = F q := by
  cases q with
  | A | B | C =>
    obtain ⟨i,rfl⟩ := to_pt e
    first | rw [r.A,s.A] | rw [r.B,s.B] | rw [r.C,s.C]
  | AB | CA | CB =>
    obtain ⟨i,rfl⟩ := to_pt e.1
    obtain ⟨j,rfl⟩ := to_pt e.2
    first | rw [r.AB,s.AB] | rw [r.CA,s.CA] | rw [r.CB,s.CB]
  | T =>
    obtain ⟨i,rfl⟩ := to_pt e.1
    obtain ⟨j,rfl⟩ := to_pt e.2.1
    obtain ⟨k,rfl⟩ := to_pt e.2.2
    rw [r.T,s.T]

def regular (u : ℝ) : Data :=
  ⟨u,max (3*u-1/2) 0,max (2*u-1/2) 0,max (2*u-1/2) 0,max (2*u-1/2) 0⟩

def ideal (h : ℝ) : Data :=
  ⟨m₀ h,2*m₀ h-m₁ h-m₂ h,m₀ h-m₁ h,m₀ h-m₁ h,m₀ h-m₁ h⟩

end FlagResolution.Window
