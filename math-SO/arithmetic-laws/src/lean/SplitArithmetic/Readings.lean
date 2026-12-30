import SplitArithmetic.Rectangle

/-! The two oracles. A shift refers to the SAME named unit in every
question. The class in the existential answer may change. -/
namespace SplitArithmetic

def readings (T : Op) (r s : ℤ) := det (mix T r s)

def shifted (m : ℤ) (T : Op) (r k : ℤ) :=
  ∃ z : Plane, level m z ∧ act T up = r • up + k • z

def ordinary (T : Op) (r k : ℤ) := ∃ z : Plane, act T up = r • up + k • z

def sameReplies (m : ℤ) (T U : Op) := readings T = readings U ∧
  ∀ r k : ℤ, 0 < k → (shifted m T r k ↔ shifted m U r k)

theorem ordinary_case (T : Op) (r k : ℤ) : shifted 1 T r k ↔ ordinary T r k := by
  simp [shifted, ordinary, level]

theorem shift_arithmetic (m : ℤ) (T : Op) (r k : ℤ) :
    shifted m T r k ↔ k ∣ T.b ∧ m*k ∣ T.d-r := by
  rw [shifted, act_up]
  constructor
  · rintro ⟨⟨x,y⟩,h,e⟩
    change m ∣ y at h
    obtain ⟨z,rfl⟩ := h
    have a := congrArg Prod.fst e
    have b := congrArg Prod.snd e
    simp [up] at a b
    exact ⟨⟨x,a⟩, z, by rw [b]; ring⟩
  rintro ⟨⟨x,h⟩, ⟨y,g⟩⟩
  refine ⟨(x,m*y), dvd_mul_right m y, ?_⟩
  ext <;> simp [up, h]
  linear_combination g

theorem read_invariants (T : Op) :
    readings T 0 1 = det T ∧ readings T 1 1 - 1 - readings T 0 1 = trace T := by
  simp only [readings,det_identity]
  constructor <;> ring

theorem same_readings (S T : Op) :
    readings S = readings T ↔ trace S = trace T ∧ det S = det T := by
  constructor
  · intro g
    rw [← (read_invariants S).2, ← (read_invariants T).2, ← (read_invariants S).1,
      ← (read_invariants T).1, g]
    exact ⟨rfl,rfl⟩
  rintro ⟨a,b⟩
  funext r s
  rw [readings, readings, det_identity, det_identity, a, b]

def sameTag (m : ℤ) (S T : Op) := |S.b| = |T.b| ∧ m*S.b ∣ T.d-S.d

theorem any_shift (m : ℤ) (T : Op) (k : ℤ) : (∃ r, shifted m T r k) ↔ k ∣ T.b := by
  constructor
  · rintro ⟨r,h⟩
    exact ((shift_arithmetic _ _ _ _).mp h).1
  exact fun h => ⟨T.d,(shift_arithmetic _ _ _ _).mpr ⟨h,by simp⟩⟩

theorem tag_of_replies {m : ℤ} {S T : Op} (s : S.b ≠ 0) (t : T.b ≠ 0)
    (g : sameReplies m S T) : sameTag m S T := by
  have a : shifted m S S.d |S.b| := (shift_arithmetic _ _ _ _).mpr
    ⟨(abs_dvd _ _).mpr (dvd_refl _), by simp⟩
  have b : shifted m T T.d |T.b| := (shift_arithmetic _ _ _ _).mpr
    ⟨(abs_dvd _ _).mpr (dvd_refl _), by simp⟩
  obtain ⟨x,y⟩ := (shift_arithmetic _ _ _ _).mp ((g.2 _ _ (abs_pos.mpr s)).mp a)
  have z := ((shift_arithmetic _ _ _ _).mp ((g.2 _ _ (abs_pos.mpr t)).mpr b)).1
  refine ⟨Int.dvd_antisymm (abs_nonneg _) (abs_nonneg _) ((dvd_abs _ _).mpr x) ((dvd_abs _ _).mpr z), ?_⟩
  rcases le_total 0 S.b with p | p
  · rwa [abs_of_nonneg p] at y
  rwa [abs_of_nonpos p, mul_neg, neg_dvd] at y

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {P M : ArrayZ ι} {q : Label ι} {m : ℤ}

theorem shifted_class (s : Sheet P) (f : Frame P q m) (T : Op) (r k : ℤ) :
    shifted m T r k ↔ ∃ z, Bag z ∧ trays P z ∧ act T up = r • up + k • q z := by
  constructor
  · rintro ⟨w,h,e⟩
    obtain ⟨z,b,rfl⟩ := f.toChart.represent s w
    exact ⟨z,b,(tray_test s f.toChart z b).mpr ((f.stationary _).mpr h),e⟩
  rintro ⟨z,b,h,e⟩
  exact ⟨q z,(f.stationary _).mp ((tray_test s f.toChart z b).mp h),e⟩

end SplitArithmetic
