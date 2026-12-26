module

public import SmithLayers.Minors
public import SmithLayers.Global
public import SmithLayers.FiveSpectrum

@[expose] public section

noncomputable section
namespace SmithLayers.Signed
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Integral SmithLayers.Measure SmithLayers.Weighted Finset
open scoped ENNReal

def seven : Matrix (Fin 3) (Fin 7) ℤ :=
  !![1,0,0,-1,1,1,0;0,1,0,-1,1,0,1;0,0,1,-1,0,1,1]

def digits (m : ℕ) (j : Fin 7) : Fin 5 := ⟨m/5^j.val%5,Nat.mod_lt _ (by decide)⟩
def weights : Fin 5 → ℤ × ℤ := ![(0,0),(1,0),(0,1),(1,1),(1,-1)]

def stack (m : ℕ) : Matrix (Fin 6) (Fin 7) ℤ :=
  Matrix.of fun i j =>
    let p := weights (digits m j)
    (if i.val < 3 then p.1 else p.2) * seven ⟨i.val % 3,Nat.mod_lt _ (by decide)⟩ j

def test : Matrix (Fin 6) (Fin 7) ℤ :=
  !![1,0,0,0,1,1,0;0,1,0,0,1,0,1;0,0,1,0,0,1,1;
    -1,0,0,0,1,1,0;0,-1,0,0,1,0,1;0,0,-1,0,0,1,1]

theorem decode : stack 58249 = test := by
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  decide +kernel

def V : Matrix (Fin 7) (Fin 7) ℤ :=
  !![1,0,0,-1,0,0,0;
    0,1,0,-1,1,0,0;
    0,0,1,0,-1,-2,0;
    0,0,0,0,0,0,1;
    0,0,0,1,-1,-1,0;
    0,0,0,0,1,1,0;
    0,0,0,0,0,1,0]

def W : Matrix (Fin 7) (Fin 7) ℤ :=
  !![1,0,0,0,1,1,0;
    0,1,0,0,1,0,1;
    0,0,1,0,0,1,1;
    0,0,0,0,1,1,0;
    0,0,0,0,0,1,-1;
    0,0,0,0,0,0,1;
    0,0,0,1,0,0,0]

def X : Matrix (Fin 7) (Fin 6) ℤ :=
  !![1,0,0,0,0,0;
    0,1,0,0,0,0;
    0,0,1,0,0,0;
    1,0,0,1,0,0;
    1,-1,0,1,-1,0;
    -1,1,1,-1,1,1;
    0,0,0,0,0,0]

def Y : Matrix (Fin 6) (Fin 7) ℤ :=
  !![1,0,0,0,0,0,0;
    0,1,0,0,0,0,0;
    0,0,1,0,0,0,0;
    -1,0,0,1,0,0,0;
    0,-1,0,1,-1,0,0;
    0,0,-1,0,1,1,0]


def factors : Fin 7 → ℤ := ![1,1,1,2,2,4,0]

set_option maxRecDepth 8192 in
theorem changes :
    V * W = 1 ∧ W * V = 1 ∧ X * (test * V) = Matrix.diagonal factors ∧
      Y * Matrix.diagonal factors = test * V := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    simp only [← Matrix.ext_iff,Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    decide +kernel

theorem ordered : ∀ i j, i ≤ j → factors i ∣ factors j := by decide +kernel

theorem smith : Smith (stack 58249) factors := by
  rw [decode]
  refine ⟨Reform.rectangular ⟨V,W,X,Y,changes⟩,by unfold OrderedFactors; decide +kernel⟩

theorem divisors : Divisor test 1 1 ∧ Divisor test 2 1 ∧ Divisor test 3 1 ∧
    Divisor test 4 2 ∧ Divisor test 5 4 ∧ Divisor test 6 16 := by
  have t := smith
  rw [decode] at t
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have e := initial_divisor t ordered (show 1 ≤ 7 by decide)
    rw [show (∏ j, factors (Fin.castLE (show 1 ≤ 7 by decide) j)) = 1 by decide +kernel] at e
    exact e
  · have e := initial_divisor t ordered (show 2 ≤ 7 by decide)
    rw [show (∏ j, factors (Fin.castLE (show 2 ≤ 7 by decide) j)) = 1 by decide +kernel] at e
    exact e
  · have e := initial_divisor t ordered (show 3 ≤ 7 by decide)
    rw [show (∏ j, factors (Fin.castLE (show 3 ≤ 7 by decide) j)) = 1 by decide +kernel] at e
    exact e
  · have e := initial_divisor t ordered (show 4 ≤ 7 by decide)
    rw [show (∏ j, factors (Fin.castLE (show 4 ≤ 7 by decide) j)) = 2 by decide +kernel] at e
    exact e
  · have e := initial_divisor t ordered (show 5 ≤ 7 by decide)
    rw [show (∏ j, factors (Fin.castLE (show 5 ≤ 7 by decide) j)) = 4 by decide +kernel] at e
    exact e
  · have e := initial_divisor t ordered (show 6 ≤ 7 by decide)
    rw [show (∏ j, factors (Fin.castLE (show 6 ≤ 7 by decide) j)) = 16 by decide +kernel] at e
    exact e

theorem loss :
    (intMatrixCast ℚ (stack 58249)).rank = 6 ∧
    (intMatrixCast (ZMod 2) (stack 58249)).rank = 3 ∧
    (columns (stack 58249)).relIndex (saturation (columns (stack 58249))) = 16 := by
  rw [smith.rank,smith.rank,smith.1.index,volume_all]
  decide +kernel



open SmithLayers.Tensor AbsoluteShtuka.Laws

theorem depth_two {D : Data} (h : Arithmetic D) {I : Type} [Fintype I] [DecidableEq I]
    (U : D.q.M.Sub I) :
    let R := copies (Fin 7) U
    let M := amp I (stack 58249)
    cost D two 1 M R = 3 * dim D.q.M U ∧
    cost D two 2 M R = 4 * dim D.q.M U ∧
    full D two M R = 4 * dim D.q.M U := by
  have f : padicValInt two.val 2 = 1 := prime_order two 1 |>.trans (by rfl)
  have g : padicValInt two.val 4 = 2 := by
    rw [show (4:ℤ) = (↑two.val : ℤ)^2 by decide,prime_order]
  dsimp only
  rw [(smith_repeated h two U smith 1).2.1, (smith_repeated h two U smith 2).2.1,
    (smith_repeated h two U smith 0).1]
  norm_num [Fin.sum_univ_succ,factors,padicValInt.zero,padicValInt.one,f,g]


end SmithLayers.Signed
