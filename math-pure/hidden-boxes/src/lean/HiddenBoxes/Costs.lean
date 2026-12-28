module

public import HiddenBoxes.Boxes

@[expose] public section
noncomputable section
namespace HiddenBoxes


/-- Length of the part of an interval lying to the left of t. -/
def before (i : Span) (t : ℝ) := min t i.b - min t i.a

theorem before_mono (i : Span) : Monotone (before i) := by
  intro t u h
  unfold before
  have j := i.ord
  rcases le_total u i.a with ha|ha
  · rw [min_eq_left (h.trans (ha.trans j)),min_eq_left (h.trans ha),
        min_eq_left (ha.trans j),min_eq_left ha]
    simp
  rw [min_eq_right ha]
  rcases le_total t i.a with hb|hb
  · rw [min_eq_left (hb.trans j),min_eq_left hb,sub_self]
    exact sub_nonneg.mpr (le_min ha j)
  rw [min_eq_right hb]
  have m := min_le_min_right i.b h
  linarith

theorem before_left (i : Span) : before i 0 = 0 := by
  simp [before,min_eq_left i.left,min_eq_left (i.left.trans i.ord)]
theorem before_right (i : Span) : before i 16 = width i := by
  simp [before,min_eq_right i.right,min_eq_right (i.ord.trans i.right),width]

def L (x : ℝ) := (min x 8 - min x 6)/2
def H (b : Bool) (x : ℝ) :=
  if b then min x 9 - min x 8 else min x 16 - min x 15
def R (b : Bool) (x : ℝ) :=
  if b then (min x 12 - min x 10)/2 else 0
def D (b : Bool) (x : ℝ) := L x-H b x
def donor (b : Bool) (x : ℝ) := if b then (L x + R b x)/2 else L x
def S (b : Bool) (x : ℝ) := H b x-donor b x
def high (b : Bool) : Span :=
  if b then ⟨8,9,by norm_num,by norm_num,by norm_num⟩
  else ⟨15,16,by norm_num,by norm_num,by norm_num⟩

def shift (f : ℝ → ℝ) (i : Span) := f i.b-f i.a

theorem read_low (i : Span) : shift L i = (before i 8-before i 6)/2 := by
  simp only [shift,L,before,min_comm i.b,min_comm i.a]
  ring
theorem read_high (i : Span) (b : Bool) :
    shift (H b) i = if b then before i 9-before i 8 else before i 16-before i 15 := by
  cases b <;> simp [shift,H,before,min_comm i.b,min_comm i.a] <;> ring
theorem read_spare (i : Span) (b : Bool) :
    shift (R b) i = if b then (before i 12-before i 10)/2 else 0 := by
  cases b <;> simp [shift,R,before,min_comm i.b,min_comm i.a]; ring

structure Slice (q l h r t : ℝ) : Prop where
  low : 0 ≤ l
  high : 0 ≤ h
  spare : 0 ≤ r
  sent : 0 ≤ t
  budget : 2*(l+r)+h ≤ q
  capacity : t ≤ l+r

theorem allocate (i : Span) (b : Bool) :
    Slice (width i) (shift L i) (shift (H b) i) (shift (R b) i) (shift (donor b) i) := by
  have m := before_mono i
  have a := m (show (0:ℝ) ≤ 6 by norm_num)
  have c := m (show (6:ℝ) ≤ 8 by norm_num)
  have d := m (show (8:ℝ) ≤ 9 by norm_num)
  have e := m (show (9:ℝ) ≤ 10 by norm_num)
  have f := m (show (10:ℝ) ≤ 12 by norm_num)
  have g := m (show (12:ℝ) ≤ 15 by norm_num)
  have k := m (show (15:ℝ) ≤ 16 by norm_num)
  rw [before_left] at a
  have q := before_right i
  have eq : shift (donor b) i = if b then (shift L i + shift (R b) i)/2 else shift L i := by
    cases b <;> simp [shift,donor]; ring
  rw [eq, read_high, read_low, read_spare]
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
    constructor <;> linarith

def ramp (a b x : ℝ) := (min x b - min x a)/(b-a)

theorem ramp_part (x a b : ℝ) (h : a < b) : 0 ≤ ramp a b x ∧ ramp a b x ≤ 1 := by
  unfold ramp
  have p := sub_pos.mpr h
  constructor
  · exact div_nonneg (sub_nonneg.mpr (min_le_min_left x h.le)) p.le
  rw [div_le_iff₀ p]
  rcases le_total x a with c|c
  · rw [min_eq_left c,min_eq_left (c.trans h.le)]
    linarith
  rw [min_eq_right c]
  linarith [min_le_right x b]

theorem ramp_ord (x a b c d : ℝ) (h : a < b) (j : b ≤ c) (k : c < d) :
    ramp c d x ≤ ramp a b x := by
  rcases le_total x b with r|r
  · have e : ramp c d x = 0 := by
      simp [ramp,min_eq_left (r.trans j),min_eq_left ((r.trans j).trans k.le)]
    rw [e]; exact (ramp_part x a b h).1
  have e : ramp a b x = 1 := by
    simp [ramp,min_eq_right r,min_eq_right (h.le.trans r),ne_of_gt (sub_pos.mpr h)]
  rw [e]; exact (ramp_part x c d k).2

theorem ramps (b : Bool) (x : ℝ) :
    0 ≤ R b x ∧ R b x ≤ H b x ∧ H b x ≤ L x ∧ L x ≤ 1 := by
  have u := ramp_part x 6 8 (by norm_num)
  have v := ramp_part x 15 16 (by norm_num)
  have w := ramp_part x 10 12 (by norm_num)
  have j := ramp_ord x 6 8 15 16 (by norm_num) (by norm_num) (by norm_num)
  have k := ramp_ord x 6 8 8 9 (by norm_num) (by norm_num) (by norm_num)
  have m := ramp_ord x 8 9 10 12 (by norm_num) (by norm_num) (by norm_num)
  norm_num only [ramp, show (8:ℝ)-6=2 by norm_num,show (9:ℝ)-8=1 by norm_num,
    show (16:ℝ)-15=1 by norm_num,show (12:ℝ)-10=2 by norm_num,div_one] at *
  cases b
  · exact ⟨le_rfl,v.1,j,u.2⟩
  exact ⟨w.1,m,k,u.2⟩

theorem sigma_size (b : Bool) (x : ℝ) : |S b x| ≤ 1/ends (high b) := by
  obtain ⟨a,c,d,e⟩ := ramps b x
  unfold S donor
  cases b <;> norm_num [ends,high,abs_le] <;> constructor <;> linarith


theorem triple {x y z u v w : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (c : 0 ≤ z)
    (h : x ≤ u) (k : y ≤ v) (m : z ≤ w) : x*y*z ≤ u*v*w := by
  have d := a.trans h
  have e := b.trans k
  gcongr

theorem mass {q₁ q₂ q₃ l₁ l₂ l₃ h₁ h₂ h₃ r₁ r₂ r₃ t₁ t₂ t₃ : ℝ}
    (a : Slice q₁ l₁ h₁ r₁ t₁) (b : Slice q₂ l₂ h₂ r₂ t₂) (c : Slice q₃ l₃ h₃ r₃ t₃) :
    0 ≤ q₁*q₂*q₃ + 2*(l₁-h₁)*(l₂-h₂)*(l₃-h₃)+(h₁-t₁)*(h₂-t₂)*(h₃-t₃) := by
  obtain ⟨al,ah,ar,at',ab,ac⟩ := a
  obtain ⟨bl,bh,br,bt,bb,bc⟩ := b
  obtain ⟨cl,ch,cr,ct,cb,cc⟩ := c
  let x := l₁+r₁
  let y := l₂+r₂
  let z := l₃+r₃
  have lx : l₁ ≤ x := le_add_of_nonneg_right ar
  have ly : l₂ ≤ y := le_add_of_nonneg_right br
  have lz : l₃ ≤ z := le_add_of_nonneg_right cr
  have hx := al.trans lx
  have hy := bl.trans ly
  have hz := cl.trans lz
  have Q : (2*x+h₁)*(2*y+h₂)*(2*z+h₃) ≤ q₁*q₂*q₃ :=
    triple (by positivity) (by positivity) (by positivity) ab bb cb
  change t₁ ≤ x at ac
  change t₂ ≤ y at bc
  change t₃ ≤ z at cc
  have t := triple at' bt ct ac bc cc
  have t1 := triple at' bh ch ac le_rfl le_rfl
  have t2 := triple ah bt ch le_rfl bc le_rfl
  have t3 := triple ah bh ct le_rfl le_rfl cc
  have l1 := triple ah bl cl le_rfl ly lz
  have l2 := triple al bh cl lx le_rfl lz
  have l3 := triple al bl ch lx ly le_rfl
  linarith only [Q,t,t1,t2,t3,l1,l2,l3,
    show 0 ≤ x*y*z by positivity,show 0 ≤ x*y*h₃ by positivity,
    show 0 ≤ x*h₂*z by positivity,show 0 ≤ h₁*y*z by positivity,
    show 0 ≤ h₁*h₂*z by positivity,show 0 ≤ h₁*y*h₃ by positivity,
    show 0 ≤ x*h₂*h₃ by positivity,show 0 ≤ l₁*l₂*l₃ by positivity,
    show 0 ≤ l₁*h₂*h₃ by positivity,show 0 ≤ h₁*l₂*h₃ by positivity,
    show 0 ≤ h₁*h₂*l₃ by positivity,show 0 ≤ t₁*t₂*h₃ by positivity,
    show 0 ≤ t₁*h₂*t₃ by positivity,show 0 ≤ h₁*t₂*t₃ by positivity]

/-- CDF values in units of 1/4096, with arguments measured in sixteenths. -/
def raw (a b c : Bool) : Table := fun x y z => x*y*z+2*D a x*D b y*D c z
def fixed (a b c : Bool) : Table :=
  fun x y z => raw a b c x y z + S a x*S b y*S c z

theorem nonnegative (a b c : Bool) : increasing (fixed a b c) := by
  intro i j k
  have m := mass (allocate i a) (allocate j b) (allocate k c)
  unfold box fixed raw D S
  unfold width shift at m
  linear_combination m

theorem high_reading (a b c : Bool) : box (raw a b c) (high a) (high b) (high c) = -1 := by
  have val (u : Bool) : width (high u) = 1 ∧ shift (D u) (high u) = -1 := by
    cases u <;> norm_num [high,width,shift,D,H,L]
  have e : ∀ i j k, box (raw a b c) i j k = width i*width j*width k +
      2*shift (D a) i*shift (D b) j*shift (D c) k := by
    intros
    unfold box raw width shift
    ring
  rw [e,(val a).1,(val b).1,(val c).1,(val a).2,(val b).2,(val c).2]
  norm_num

theorem at_end (b : Bool) : D b 16 = 0 ∧ S b 16 = 0 := by
  cases b <;> norm_num [D,S,L,H,donor,R]

theorem exact_pairs (a b c : Bool) : agrees (raw a b c) (fixed a b c) := by
  rintro x y z _ _ _ (rfl|rfl|rfl) <;>
    simp [fixed,(at_end a).2,(at_end b).2,(at_end c).2]

def price (a b c : Bool) := 1/ends (high a)*(1/ends (high b))*(1/ends (high c))

theorem attained (a b c : Bool) : close (raw a b c) (fixed a b c) (price a b c) := by
  intro x y z _ _ _
  simp only [fixed,sub_add_cancel_left,abs_neg,abs_mul]
  exact triple (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    (sigma_size a x) (sigma_size b y) (sigma_size c z)

theorem optimal (a b c : Bool) (g : Table) (e : ℝ) (m : increasing g)
    (p : agrees (raw a b c) g) (h : close (raw a b c) g e) : price a b c ≤ e := by
  have lb := fraction_box _ _ (high a) (high b) (high c) e h p m
  rw [high_reading,neg_neg] at lb
  unfold price
  rw [div_mul_div_comm,div_mul_div_comm,div_le_iff₀ (mul_pos (mul_pos (ends_pos _) (ends_pos _)) (ends_pos _))]
  linarith


theorem pair_product (a b c : Bool) (x y : ℝ) :
    fixed a b c x y 16 = 16*x*y ∧ fixed a b c x 16 y = 16*x*y ∧
    fixed a b c 16 x y = 16*x*y := by
  simp only [fixed,raw,(at_end a).1,(at_end b).1,(at_end c).1,(at_end a).2,(at_end b).2,(at_end c).2]
  constructor
  · ring
  constructor <;> ring

theorem at_zero (b : Bool) : D b 0 = 0 ∧ S b 0 = 0 := by
  cases b <;> norm_num [D,S,L,H,donor,R]

theorem grounded (a b c : Bool) (x y : ℝ) :
    fixed a b c x y 0 = 0 ∧ fixed a b c x 0 y = 0 ∧ fixed a b c 0 x y = 0 := by
  simp [fixed,raw,(at_zero a).1,(at_zero b).1,(at_zero c).1,
    (at_zero a).2,(at_zero b).2,(at_zero c).2]
end HiddenBoxes
