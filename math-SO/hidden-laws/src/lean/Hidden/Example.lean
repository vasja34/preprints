import Hidden.Plane

namespace Hidden

/-- sec:pair|One column can be fixed by the identity -/
theorem east : allowed 1 0 0 1 ∧ applyRows 1 0 0 1 1 0 = (1,0) := by
  simp [allowed,applyRows]

/-- sec:pair|The other column can be erased by the zero action -/
theorem north : allowed 0 0 0 0 ∧ applyRows 0 0 0 0 0 1 = (0,0) := by
  simp [allowed,applyRows]

/-- sec:pair|The joint projection is impossible in the restricted ring -/
theorem obstruction (a b c d : ℤ) (ok : allowed a b c d)
    (ha : applyRows a b c d 1 0 = (1,0)) : applyRows a b c d 0 1 ≠ (0,0) := by
  intro hb
  simp [applyRows] at ha hb
  simp [allowed,ha.1,ha.2,hb.1,hb.2] at ok

/-- sec:pair|Reading a common pair of outputs retrieves all four entries -/
theorem columns (a b c d : ℤ) :
    (applyRows a b c d 1 0,applyRows a b c d 0 1) = ((a,c),(b,d)) := by
  simp [applyRows]

/-- sec:pair|Three integer outputs giving a three-cycle after reduction modulo two -/
theorem three_cycle : allowed 1 1 1 0 ∧ applyRows 1 1 1 0 1 0 = (1,1) ∧
    applyRows 1 1 1 0 0 1 = (1,0) ∧ applyRows 1 1 1 0 1 1 = (2,1) := by
  norm_num [allowed,applyRows]

end Hidden
