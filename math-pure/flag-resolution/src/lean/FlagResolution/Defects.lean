module

public import FlagResolution.IntegralRanks

/-! # The center and step errors as nonnegative multiples of one rank unit -/

@[expose] public section
noncomputable section
namespace FlagResolution

/-- The error hypothesis is needed only on the displayed query set. -/
def Close (R F : Query → ℝ) (δ : ℝ) (s : Set Query) :=
  ∀ i ∈ s, |R i - F i| ≤ δ

theorem Close.subset {R F : Query → ℝ} {δ : ℝ} {s t : Set Query}
    (h : Close R F δ s) (ht : t ⊆ s) : Close R F δ t := fun i hi => h i (ht hi)

def baseTests : Set Query := {.AB 0 0,.A 0,.B 0,.CA 0 0,.CB 0 0}

def center (R : Query → ℝ) :=
  R (.AB 0 0) + (1 - R (.A 0)) - R (.B 0) + R (.CA 0 0) + R (.CB 0 0)

def stepTests (c a b : ℝ) : Set Query :=
  {.T c (-a) (-b), .C c, .A (-a), .B (-b), .CA a (-a), .CB b (-b)}

def defect (R : Query → ℝ) (c a b : ℝ) :=
  R (.T c (-a) (-b)) - R (.C c) + (1 - R (.A (-a))) + (1 - R (.B (-b))) +
    R (.CA a (-a)) + R (.CB b (-b))

variable (w : Draw)

theorem center_nn : 0 ≤ center w.read := by
  unfold center
  linarith [w.ab 0 0,(w.bounded (.CA 0 0)).1,(w.bounded (.CB 0 0)).1]

theorem center_le : 2 * w.read (.C 0) ≤ 1 + center w.read := by
  unfold center
  linarith [w.ca 0 0,w.cb 0 0,(w.bounded (.AB 0 0)).1]

theorem center_int : UnitsOf w (center w.read) := by
  open UnitsOf in
    exact ((((read w _).add ((one w).sub (read w _))).sub (read w _)).add
      (read w _)).add (read w _)

theorem defect_nn (c a b : ℝ) : 0 ≤ defect w.read c a b := by
  unfold defect
  linarith [w.tri c (-a) (-b),(w.bounded (.CA a (-a))).1,(w.bounded (.CB b (-b))).1]

theorem step_le (c a b : ℝ) :
    w.read (.C a) + w.read (.C b) ≤ w.read (.C c) + defect w.read c a b := by
  unfold defect
  linarith [w.ca a (-a),w.cb b (-b),(w.bounded (.T c (-a) (-b))).1]

theorem defect_int (c a b : ℝ) : UnitsOf w (defect w.read c a b) := by
  open UnitsOf in
    exact (((((read w _).sub (read w _)).add ((one w).sub (read w _))).add
      ((one w).sub (read w _))).add (read w _)).add (read w _)

theorem center_mean (P : Law) : Report P (fun v => center v.read) (center P.mean) := by
  open Report in
    exact ((((read P _).add ((const P _).sub (read P _))).sub (read P _)).add
      (read P _)).add (read P _)

theorem defect_mean (P : Law) (c a b : ℝ) :
    Report P (fun v => defect v.read c a b) (defect P.mean c a b) := by
  open Report in
    exact (((((read P _).sub (read P _)).add ((const P _).sub (read P _))).add
      ((const P _).sub (read P _))).add (read P _)).add (read P _)

variable {R F : Query → ℝ} {δ : ℝ}

theorem center_close (h : Close R F δ baseTests) : center R ≤ center F + 5*δ := by
  unfold center
  have e i hi := abs_le.mp (h i hi)
  linarith [e (.AB 0 0) (by simp [baseTests]), e (.A 0) (by simp [baseTests]),
    e (.B 0) (by simp [baseTests]),e (.CA 0 0) (by simp [baseTests]),
    e (.CB 0 0) (by simp [baseTests])]

theorem defect_close {c a b : ℝ} (h : Close R F δ (stepTests c a b)) :
    defect R c a b ≤ defect F c a b + 6*δ := by
  unfold defect
  have e i hi := abs_le.mp (h i hi)
  linarith [e (.T c (-a) (-b)) (by simp [stepTests]), e (.C c) (by simp [stepTests]),
    e (.A (-a)) (by simp [stepTests]), e (.B (-b)) (by simp [stepTests]),
    e (.CA a (-a)) (by simp [stepTests]), e (.CB b (-b)) (by simp [stepTests])]

variable {q : ℝ → ℝ}
theorem center_flat (half : q 0 = 1/2) : center (flat q) = 0 := by
  simp [center,flat,pair,half]
  norm_num

theorem defect_flat {c a b : ℝ} (x : c < a) (y : c < b) (z : 0 < a+b) :
    defect (flat q) c a b = q (a+b-c) := by
  have h : inside c (-a) (-b) := ⟨by linarith,by linarith,by linarith⟩
  simp only [defect,flat,h,ite_true,pair,add_neg_cancel,lt_self_iff_false,ite_false,
    show -(c + -a + -b) = a+b-c by ring]
  ring

end FlagResolution
