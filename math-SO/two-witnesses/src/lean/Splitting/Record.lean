import Splitting.Fork

/-!
The common one-input record on the one-line family at three.
The comparison fixes one input and retains both coordinates of its output.
The depth b and the observation modulus m are independent.
-/
namespace Splitting.Actions.Record

/-- A comparison family preserving the second axis modulo three. -/
def Preserves (T : SixMatrix) : Prop := 3 ∣ T.y

/-- An individual response at one supplied input. -/
def Reaches (a : Int) (b : Nat) (v w : Int × Int) : Prop :=
  ∃ T : SixMatrix, ForkWorld a b T ∧ sixAct T v = w

theorem preserves {a : Int} {b : Nat} (hb : 0 < b) {T : SixMatrix} (h : ForkWorld a b T) :
    Preserves T := by
  cases b with
  | zero => omega
  | succ n =>
    have h3 : (3 : Int) ∣ 3^(n + 1) := ⟨3^n, by rw [Int.pow_succ]; ac_rfl⟩
    obtain ⟨k, hk⟩ := Int.dvd_trans h3 h.2
    exact ⟨k - a * T.z, by grind⟩

/-- Lift a signed inverse by one power of three at a time. -/
theorem unit_power {D : Int} (hD : ¬ 3 ∣ D) (b : Nat) :
    ∃ c k : Int, c * D + 3^b * k = 1 := by
  have first : ∃ e f : Int, e * D + 3 * f = 1 := by
    by_cases h : D % 3 = 1
    · exact ⟨1, -(D / 3), by omega⟩
    · exact ⟨-1, D / 3 + 1, by omega⟩
  induction b with
  | zero => exact ⟨0, 1, by simp⟩
  | succ b ih =>
    obtain ⟨e, f, hf⟩ := first
    obtain ⟨c, k, hk⟩ := ih
    refine ⟨c + 3^b * k * e, k * f, ?_⟩
    rw [Int.pow_succ]
    calc
      _ = c * D + 3^b * k * (e * D + 3 * f) := by grind
      _ = 1 := by rw [hf, Int.mul_one, hk]

theorem full_unit (a y : Int) {x : Int} (hx : ¬ 3 ∣ x) :
    ¬ 3 ∣ x * x + 3 * a * y * y := by
  have sq := fork_unit_square x hx
  have part : 3 ∣ 3 * a * y * y := ⟨a * y * y, by grind⟩
  omega

theorem reduced_unit (r : Int) {a y : Int} (ha : ¬ 3 ∣ a) (hy : ¬ 3 ∣ y) :
    ¬ 3 ∣ 3 * r * r + a * y * y := by
  obtain ⟨k, hk⟩ := fork_unit_square y hy
  rintro ⟨t, ht⟩
  apply ha
  refine ⟨t - r * r + a * k, ?_⟩
  calc
    a = a * (1 - y * y) + a * y * y := by grind
    _ = _ := by rw [hk]; grind

/-- rI + t N_a with N_a having rows (0,-3a) and (1,0). -/
def pencil (a r t : Int) : SixMatrix := ⟨r, -3 * a * t, t, r⟩

theorem correction_member (a r t c k : Int) (b : Nat) (T : SixMatrix) :
    ForkWorld a b (forkLinear c (3^b * k) (pencil a r t) T) := by
  dsimp [ForkWorld, forkLinear, pencil]
  exact ⟨⟨k * (T.x - T.w), by grind⟩, ⟨k * (T.y + 3 * a * T.z), by grind⟩⟩

theorem act_linear (c d : Int) (P Q : SixMatrix) (v : Int × Int) :
    sixAct (forkLinear c d P Q) v =
      (c * (sixAct P v).1 + d * (sixAct Q v).1, c * (sixAct P v).2 + d * (sixAct Q v).2) := by
  dsimp [forkLinear, sixAct]
  grind

/-- The correction works over the integers, before any output reduction. -/
theorem correct (a : Int) (b : Nat) (T : SixMatrix) (v : Int × Int) (r t D : Int)
    (hD : ¬ 3 ∣ D)
    (eq : sixAct (pencil a r t) v = (D * (sixAct T v).1, D * (sixAct T v).2)) :
    Reaches a b v (sixAct T v) := by
  obtain ⟨c, k, hk⟩ := unit_power hD b
  refine ⟨_, correction_member a r t c k b T, ?_⟩
  rw [act_linear, eq]
  calc
    _ = ((c * D + 3^b * k) * (sixAct T v).1, (c * D + 3^b * k) * (sixAct T v).2) := by
      dsimp only
      grind
    _ = sixAct T v := by rw [hk, Int.one_mul, Int.one_mul]

theorem full_coordinates (a x y u v : Int) :
    sixAct (pencil a (x * u + 3 * a * y * v) (x * v - y * u)) (x, y) =
      ((x * x + 3 * a * y * y) * u, (x * x + 3 * a * y * y) * v) := by
  dsimp [sixAct, pencil]
  grind

/-- Input (3r,y) and output (3u,v). Remove the common factor in the first row. -/
theorem reduced_coordinates (a r y u v : Int) :
    sixAct (pencil a (3 * r * u + a * y * v) (r * v - y * u)) (3 * r, y) =
      ((3 * r * r + a * y * y) * (3 * u), (3 * r * r + a * y * y) * v) := by
  dsimp [sixAct, pencil]
  grind

theorem primitive_response {a : Int} (ha : ¬ 3 ∣ a) (b : Nat)
    {T : SixMatrix} (hT : Preserves T) {x y : Int} (cop : x.gcd y = 1) :
    Reaches a b (x, y) (sixAct T (x, y)) := by
  by_cases hx : 3 ∣ x
  · have hy : ¬ 3 ∣ y := by
      intro bad
      have hh := Int.dvd_coe_gcd hx bad
      rw [cop] at hh
      omega
    obtain ⟨r, rfl⟩ := hx
    have hout : 3 ∣ (sixAct T (3 * r, y)).1 :=
      Int.dvd_add (Int.dvd_mul_of_dvd_right (Int.dvd_mul_right _ _))
        (Int.dvd_mul_of_dvd_left hT)
    obtain ⟨u, hu⟩ := hout
    let v := (sixAct T (3 * r, y)).2
    apply correct a b T (3 * r, y) (3 * r * u + a * y * v) (r * v - y * u) _
      (reduced_unit r ha hy)
    rw [hu]
    exact reduced_coordinates a r y u v
  · let w := sixAct T (x, y)
    exact correct a b T (x, y) _ _ _ (full_unit a y hx)
      (full_coordinates a x y w.1 w.2)

theorem scale_input (T : SixMatrix) (d x y : Int) :
    sixAct T (d * x, d * y) =
      (d * (sixAct T (x, y)).1, d * (sixAct T (x, y)).2) := by
  dsimp [sixAct]
  grind

/-- On each given pair every action preserving the line has a representative in this world. -/
theorem response {a : Int} (ha : ¬ 3 ∣ a) (b : Nat) {T : SixMatrix} (hT : Preserves T)
    (v : Int × Int) : Reaches a b v (sixAct T v) := by
  rcases v with ⟨x, y⟩
  by_cases hz : x = 0 ∧ y = 0
  · rcases hz with ⟨rfl, rfl⟩
    exact ⟨sixZero, by simp [ForkWorld, sixZero], by simp [sixAct]⟩
  let d : Int := x.gcd y
  have cop : (x / d).gcd (y / d) = 1 := by
    by_cases hx : x = 0
    · exact Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_right (by omega)
    · exact Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_left hx
  obtain ⟨U, hu, he⟩ := primitive_response ha b hT cop
  have hx : d * (x / d) = x := Int.mul_ediv_cancel' (Int.gcd_dvd_left x y)
  have hy : d * (y / d) = y := Int.mul_ediv_cancel' (Int.gcd_dvd_right x y)
  have same : sixAct U (d * (x / d), d * (y / d)) = sixAct T (d * (x / d), d * (y / d)) := by
    rw [scale_input, scale_input T, he]
  rw [hx, hy] at same
  exact ⟨U, hu, same⟩

theorem response_iff {a : Int} (ha : ¬ 3 ∣ a) {b : Nat} (hb : 0 < b)
    (v w : Int × Int) :
    Reaches a b v w ↔ ∃ T : SixMatrix, Preserves T ∧ sixAct T v = w := by
  constructor
  · rintro ⟨T, hT, he⟩
    exact ⟨T, preserves hb hT, he⟩
  · rintro ⟨T, hT, rfl⟩
    exact response ha b hT v

theorem same_responses {a c : Int} {b d : Nat} (ha : ¬ 3 ∣ a) (hb : 0 < b)
    (hc : ¬ 3 ∣ c) (hd : 0 < d) (v w : Int × Int) :
    Reaches a b v w ↔ Reaches c d v w :=
  (response_iff ha hb v w).trans (response_iff hc hd v w).symm

/-- Arbitrary subsets are allowed. In particular this covers additive subgroups. -/
def Stable (a : Int) (b : Nat) (A : Int × Int → Prop) : Prop :=
  ∀ T : SixMatrix, ForkWorld a b T → ∀ v : Int × Int, A v → A (sixAct T v)

theorem stable_iff (a : Int) (b : Nat) (A : Int × Int → Prop) :
    Stable a b A ↔ ∀ v w, Reaches a b v w → A v → A w := by
  constructor
  · rintro h v _ ⟨T, hT, rfl⟩ hv
    exact h T hT v hv
  · exact fun h T hT v => h v _ ⟨T, hT, rfl⟩

theorem same_stable {a c : Int} {b d : Nat} (ha : ¬ 3 ∣ a) (hb : 0 < b)
    (hc : ¬ 3 ∣ c) (hd : 0 < d) (A : Int × Int → Prop) :
    Stable a b A ↔ Stable c d A := by
  rw [stable_iff, stable_iff]
  exact forall_congr' fun v => forall_congr' fun w =>
    imp_congr (same_responses ha hb hc hd v w) Iff.rfl

def digit (m : Nat) (hm : 0 < m) (z : Int) : Fin m :=
  ⟨(z % (m : Int)).toNat, by
    have bound := Int.emod_lt_of_pos z (show (0 : Int) < m by omega)
    omega⟩

def reducePair (m : Nat) (hm : 0 < m) (v : Int × Int) : Fin m × Fin m :=
  (digit m hm v.1, digit m hm v.2)

def representative {m : Nat} (v : Fin m × Fin m) : Int × Int :=
  (v.1.val, v.2.val)

/-- Reduce the outputs of the admitted integral actions at a canonical input. -/
def actAt (m : Nat) (hm : 0 < m) (T : SixMatrix) (v : Fin m × Fin m) : Fin m × Fin m :=
  reducePair m hm (sixAct T (representative v))

def ReachesAt (a : Int) (b m : Nat) (hm : 0 < m) (v w : Fin m × Fin m) : Prop :=
  ∃ T : SixMatrix, ForkWorld a b T ∧ actAt m hm T v = w

def StableAt (a : Int) (b m : Nat) (hm : 0 < m) (A : Fin m × Fin m → Prop) : Prop :=
  ∀ T : SixMatrix, ForkWorld a b T → ∀ v : Fin m × Fin m, A v → A (actAt m hm T v)

theorem reaches_at_iff (a : Int) (b m : Nat) (hm : 0 < m) (v w : Fin m × Fin m) :
    ReachesAt a b m hm v w ↔
      ∃ t : Int × Int, Reaches a b (representative v) t ∧ reducePair m hm t = w := by
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨_, ⟨T, hT, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    exact ⟨T, hT, rfl⟩

theorem same_responses_at {a c : Int} {b d : Nat} (ha : ¬ 3 ∣ a) (hb : 0 < b)
    (hc : ¬ 3 ∣ c) (hd : 0 < d) (m : Nat) (hm : 0 < m) (v w : Fin m × Fin m) :
    ReachesAt a b m hm v w ↔ ReachesAt c d m hm v w := by
  rw [reaches_at_iff, reaches_at_iff]
  exact exists_congr fun t => and_congr (same_responses ha hb hc hd _ t) Iff.rfl

theorem stable_at_iff (a : Int) (b m : Nat) (hm : 0 < m) (A : Fin m × Fin m → Prop) :
    StableAt a b m hm A ↔ ∀ v w, ReachesAt a b m hm v w → A v → A w := by
  constructor
  · rintro h v _ ⟨T, hT, rfl⟩ hv
    exact h T hT v hv
  · exact fun h T hT v => h v _ ⟨T, hT, rfl⟩

theorem same_stable_at {a c : Int} {b d : Nat} (ha : ¬ 3 ∣ a) (hb : 0 < b)
    (hc : ¬ 3 ∣ c) (hd : 0 < d) (m : Nat) (hm : 0 < m) (A : Fin m × Fin m → Prop) :
    StableAt a b m hm A ↔ StableAt c d m hm A := by
  rw [stable_at_iff, stable_at_iff]
  exact forall_congr' fun v => forall_congr' fun w =>
    imp_congr (same_responses_at ha hb hc hd m hm v w) Iff.rfl

def SameRecord (a : Int) (b : Nat) (c : Int) (d : Nat) : Prop :=
  (∀ v w, Reaches a b v w ↔ Reaches c d v w) ∧
  (∀ A, Stable a b A ↔ Stable c d A) ∧
  ∀ (m : Nat) (hm : 0 < m),
    (∀ v w, ReachesAt a b m hm v w ↔ ReachesAt c d m hm v w) ∧
    (∀ A, StableAt a b m hm A ↔ StableAt c d m hm A)

theorem same_record {a c : Int} {b d : Nat} (ha : ¬ 3 ∣ a) (hb : 0 < b)
    (hc : ¬ 3 ∣ c) (hd : 0 < d) : SameRecord a b c d :=
  ⟨same_responses ha hb hc hd, same_stable ha hb hc hd,
    fun m hm => ⟨same_responses_at ha hb hc hd m hm, same_stable_at ha hb hc hd m hm⟩⟩

/-- The source, first rival and second rival in the comparison at mark 27. -/
theorem fork_record :
    SameRecord 1 2 2 2 ∧ SameRecord 1 2 1 3 ∧ SameRecord 2 2 1 3 := by
  have h₁ : ¬ (3 : Int) ∣ 1 := by decide
  have h₂ : ¬ (3 : Int) ∣ 2 := by decide
  exact ⟨same_record h₁ (by decide) h₂ (by decide), same_record h₁ (by decide) h₁ (by decide),
    same_record h₂ (by decide) h₁ (by decide)⟩

end Splitting.Actions.Record
