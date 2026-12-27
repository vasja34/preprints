module

public import History.Observation

@[expose] public section

/-! Assemble a Window from its separate one-row, product, first-layer
and scaling inputs. The two first-layer comparisons are independent
rank statements for I and [I,1]. Both include the same ambient offset. -/
namespace History
noncomputable section
variable {E F B : Type*} [Lattice E] [OrderTop E] [Lattice F] [OrderTop F]
variable {d : Measure E} {u : Row → E} {k : ℕ} {rs : List Row}

def slice (v : Row → ℝ) (rs : List Row) (i : ℕ) :=
  ((rs.take i).map fun _ => (1:ℝ)).sum + ((rs.drop i).map v).sum

theorem next_slice (v : Row → ℝ) (rs : List Row) (i : ℕ) :
    slice v rs (i+1) - slice v rs i =
      match rs[i]? with | some r => 1 - v r | none => 0 := by
  unfold slice
  by_cases h : i < rs.length
  · rw [List.take_succ_eq_append_getElem h, List.drop_eq_getElem_cons h, List.map_append,
        List.sum_append, List.getElem?_eq_getElem h]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  · have hi := Nat.not_lt.mp h
    simp [List.take_of_length_le hi, List.take_of_length_le (hi.trans (Nat.le_succ i)),
      List.drop_eq_nil_of_le hi, List.drop_eq_nil_of_le (hi.trans (Nat.le_succ i)),
      List.getElem?_eq_none hi]

variable [Lattice B] [BoundedOrder B]
structure Tower (f : FieldRows d u F) (B : Type*) [Lattice B] [BoundedOrder B]
    (k : ℕ) (rs : List Row) where
  mass : B → ℝ
  modular : ∀ a b, mass (a ⊔ b) + mass (a ⊓ b) = mass a + mass b
  filled : ℕ → B
  grows : Monotone filled
  full : ∀ i, rs.length ≤ i → filled i = ⊤
  level : ℕ → B
  ordered : Monotone level
  first : level 0 = ⊥
  last : level k = ⊤
  row : Row → B
  pure : ∀ r t, t < k →
    mass ((row r ⊓ level (t+1)) ⊔ level t) - mass (level t) = d.d (u r)
  product : ∀ i t, t < k →
    mass ((filled i ⊓ level (t+1)) ⊔ level t) - mass (level t) =
      slice (fun r => mass ((row r ⊓ level (t+1)) ⊔ level t) - mass (level t)) rs i
  column : B
  inside : column ≤ level 1
  offset : ℝ
  identity : ∀ i, mass (filled i ⊓ level 1) + offset = f.rank (meet f.coord (rs.drop i))
  extended : ∀ i, mass ((filled i ⊓ level 1) ⊔ column) + offset =
    f.rank (meet f.coord (rs.drop i) ⊔ f.diag ⊤)

variable {f : FieldRows d u F} (T : Tower f B k rs)

theorem height_slice (i t : ℕ) (ht : t < k) :
    T.mass (T.filled i ⊓ T.level (t+1)) - T.mass (T.filled i ⊓ T.level t) =
      slice (fun r => d.d (u r)) rs i := by
  have hp := T.product i t ht
  have eq : (fun r => T.mass ((T.row r ⊓ T.level (t+1)) ⊔ T.level t) - T.mass (T.level t)) =
      fun r => d.d (u r) := funext fun r => T.pure r t ht
  rw [eq] at hp
  have hm := T.modular (T.filled i ⊓ T.level (t+1)) (T.level t)
  rw [inf_assoc, inf_eq_right.mpr (T.ordered (Nat.le_succ t))] at hm
  linarith

theorem through_levels (i t : ℕ) (ht : t ≤ k) :
    T.mass (T.filled i ⊓ T.level t) - T.mass ⊥ =
      t * slice (fun r => d.d (u r)) rs i := by
  induction t with
  | zero => simp [T.first]
  | succ t ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith [height_slice T i t ht, ih ((Nat.le_succ _).trans ht)]

theorem filled_step (i : ℕ) :
    T.mass (T.filled (i+1)) - T.mass (T.filled i) =
      k * (match rs[i]? with | some r => 1 - d.d (u r) | none => 0) := by
  have a := through_levels T (i+1) k le_rfl
  have b := through_levels T i k le_rfl
  rw [T.last, inf_top_eq] at a b
  have step := next_slice (fun r => d.d (u r)) rs i
  rw [← step, mul_sub]
  linarith

def assemble : Window f B k rs where
  mass := T.mass
  modular := T.modular
  filled := T.filled
  grows := T.grows
  step := filled_step T
  band := T.level 1
  column := T.column
  inside := T.inside
  transfer i := by linarith [T.identity i, T.extended i]

theorem full_after_rows (i : ℕ) (hi : rs.length ≤ i) :
    (assemble T).filled i = ⊤ := T.full i hi

/-- In a quotient by the k-th floor, every coefficient divisible by 3^k
kills each image. The diagonal at valuation k-1 is the column in the window. -/
structure Columns (w : Window f B k rs) where
  axis : ℕ → B
  diag : B
  multiply : ℕ → B → B
  kills : ∀ c b, 3^k ∣ c → multiply c b = ⊥
  one_band : multiply (3^(k-1)) diag = w.column

variable {w : Window f B k rs}
def inserted (x : Columns w) (h j : ℕ) : B :=
  let separate := (List.range (min j rs.length)).foldl
    (fun b r => b ⊔ x.multiply (3^h) (x.axis r)) (w.filled 0)
  if j = rs.length + 1 then separate ⊔ x.multiply (3^(h-1)) x.diag else separate

theorem vanish_columns (x : Columns w) (h : ℕ) (hk : k ≤ h) (L : List ℕ) (b : B) :
    L.foldl (fun z r => z ⊔ x.multiply (3^h) (x.axis r)) b = b := by
  induction L with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons, x.kills _ _ (pow_dvd_pow 3 hk), sup_bot_eq, ih]

theorem raw_columns (x : Columns w) (h j : ℕ) (hk : 1 ≤ k) (kh : k ≤ h) :
    inserted x h j =
      if k = h ∧ j = rs.length + 1 then w.filled 0 ⊔ w.column else w.filled 0 := by
  unfold inserted
  dsimp only
  rw [vanish_columns x h kh]
  by_cases eq : k = h
  · subst h
    simp [x.one_band]
  · have kill : 3^k ∣ (3:ℕ)^(h-1) := by
      by_contra ne
      exact eq ((delay h k hk kh).2.mp ne)
    simp [eq, x.kills _ _ kill]

theorem from_columns {a : Address} {h : ℕ} (ok : valid h a)
    {w : Window f B a.k (rows a.panel)} (x : Columns w) :
    w.mass (w.filled a.i ⊔ inserted x h a.j) - w.mass (inserted x h a.j) =
      missing d u a.k a.i (rows a.panel) +
        if active h a then q d u (rows a.panel) - q d u ((rows a.panel).drop a.i) else 0 := by
  rw [← suffix_rule w a.i (active h a)]
  unfold observed active
  rw [raw_columns x h a.j ok.1 ok.2.1]
  simp

end
end History
