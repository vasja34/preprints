module

public import SmithLayers.Work

@[expose] public section

noncomputable section
namespace SmithLayers.Observer
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open SmithLayers.Measure
open scoped ENNReal

variable {V : Type} [LinearOrder V] [Sub V] [AddCommMonoid V]

/-- A trace is a pair of rank functions sampled on the requested prefix. -/
def valid (cap : V) (a b : ℕ → V) (n : ℕ) : Prop := ∀ i < n,
  b i ≤ a i ∧ a i ≤ cap ∧ (i ≠ 0 → a (i-1) ≤ a i ∧ b (i-1) ≤ b i)

def validate (cap : V) (a b : ℕ → V) (n : ℕ) : Option V :=
  if (Finset.range n).toList.all (fun i =>
    decide (b i ≤ a i ∧ a i ≤ cap ∧ (i ≠ 0 → a (i-1) ≤ a i ∧ b (i-1) ≤ b i))) then
      some (∑ i ∈ Finset.range n, (a i - b i)) else none

variable {cap : V} {a b : ℕ → V} {n : ℕ}

theorem reject : validate cap a b n = none ↔ ¬ valid cap a b n := by
  simp [validate,List.all_eq_true,valid]

theorem accept (h : valid cap a b n) :
    validate cap a b n = some (∑ i ∈ Finset.range n, (a i - b i)) := by
  simp [validate,List.all_eq_true]
  exact h

theorem nonauthentication (k : ℕ) :
    validate 1 (fun _ => 0) (fun _ => 0) (k+1) = some (0 : ℕ) ∧
    validate 1 (fun _ => 1) (fun _ => 0) (k+1) = some (k+1 : ℕ) := by
  constructor
  · rw [accept (by simp [valid])]
    simp
  · rw [accept (by simp [valid])]
    simp

def compatible (x y n : ℤ) : Bool := decide (0 ≤ n ∧ 0 ≤ x ∧ x = y)

theorem mismatch (x y n : ℤ) :
    compatible x y n = true ↔ ∃ m N : ℕ, x = m ∧ y = m ∧ n = N := by
  simp only [compatible,decide_eq_true_eq]
  constructor
  · intro h; exact ⟨x.toNat,n.toNat,by omega,by omega,by omega⟩
  rintro ⟨_,_,e,f,g⟩
  omega

variable {D : Data} (h : Arithmetic D) (p : Nat.Primes) {I J L : Type}
  [Fintype I] [Fintype J] [Fintype L] [DecidableEq I] [DecidableEq J] [DecidableEq L]
variable (X Y : Input D J)

include h
theorem checked (n : ℕ) :
    validate (dim D.q.M (⊤ : D.q.M.Sub J)) (row p (add X Y)) (row p Y) n =
      some (directed D p n (value p X) (value p Y)) := by
  rw [← cutoff h p X Y,record]
  exact accept fun i _ => ⟨ordered h p X Y i, absolute_le h p _ i,
    fun _ => ⟨readings_grow h p _ (Nat.sub_le _ _),readings_grow h p _ (Nat.sub_le _ _)⟩⟩

end SmithLayers.Observer
