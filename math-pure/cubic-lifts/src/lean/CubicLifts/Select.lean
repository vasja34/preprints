module

public import CubicLifts.Boundary
public import CubicLifts.Decode

/-! An executable specification of the tie order. The fast implementation
visits the same candidates by grouping opposite slopes. -/
@[expose] public section
namespace CubicLifts.Search
variable {p : ℕ} [Fact p.Prime] {a : ZMod p × ZMod p}

abbrev Candidate (p : ℕ) := ZMod p × ZMod p × ZMod p

def residues (p : ℕ) := (List.range p).map (fun i : ℕ => (i : ZMod p))

theorem listed (x : ZMod p) : x ∈ residues p := by
  rw [residues,List.mem_map]
  exact ⟨x.val,List.mem_range.mpr x.val_lt,ZMod.natCast_zmod_val _⟩

def point (a : ZMod p × ZMod p) (m x : ZMod p) : ZMod p × ZMod p :=
  (x,(3*x^2+a.1)/(2*m))

def passes (a : ZMod p × ZMod p) (m x : ZMod p) : Prop :=
  slopeEquation a (-m,1) x = 0 ∧ 3*x-m^2 ≠ 0

theorem iff_point (hp : 5 ≤ p) {x m : ZMod p} (hm : m ≠ 0) :
    passes a m x ↔ ordinary a (-m,1) (point a m x) := by
  constructor
  · rintro ⟨h,hb⟩
    obtain ⟨y,hy⟩ := slope_point (two_ne hp) (neg_ne_zero.mpr hm) h
    have eq : point a m x = (x,y) := by
      have he := hy.2
      simp only [jet] at he
      exact Prod.ext rfl ((div_eq_iff (mul_ne_zero (two_ne hp) hm)).mpr
        (by linear_combination he))
    rw [eq]
    exact ⟨hy,by simpa [bend] using hb⟩
  · intro h
    exact ⟨slope_contact h.1,by simpa [point,bend] using h.2⟩

def valid (a : ZMod p × ZMod p) (w : Candidate p) : Bool :=
  let (r,l,m) := w
  decide (l.val < r.val) && decide (m ≠ 0) &&
    decide (slopeEquation a (-m,1) l = 0) && decide (3*l-m^2 ≠ 0) &&
    decide (slopeEquation a (-m,1) r = 0) && decide (3*r-m^2 ≠ 0)

theorem valid_iff (r l m : ZMod p) :
    valid a (r,l,m) ↔ l.val < r.val ∧ m ≠ 0 ∧ passes a m l ∧ passes a m r := by
  simp [valid,passes,and_assoc]

def select (a : ZMod p × ZMod p) :=
  let R := residues p
  (R ×ˢ (R ×ˢ R)).find? (valid a)

theorem finds (hp : 41 ≤ p) (hs : smooth a) : ∃ w, select a = some w := by
  obtain ⟨m,hm,hc,_⟩ := uniform_slope hp hs
  have h₅ : 5 ≤ p := by omega
  obtain ⟨P,Q,hP,hQ,hne⟩ := two_ordinary (two_ne h₅) (three_ne h₅) hs
    (Or.inr isUnit_one) ((marks_iff ..).mpr hc)
  have test (Z) (h : ordinary a (-m,1) Z) : passes a m Z.1 :=
    ⟨slope_contact h.1, by simpa [bend] using h.2⟩
  cases he : select a with
  | some w => exact ⟨_,rfl⟩
  | none =>
    exfalso
    have e (r l : ZMod p) : valid a (r,l,m) ≠ true :=
      List.find?_eq_none.mp he _ (List.mem_product.mpr
        ⟨listed r,List.mem_product.mpr ⟨listed l,listed m⟩⟩)
    have hval : P.1.val ≠ Q.1.val := fun h => hne (ZMod.val_injective p h)
    rcases lt_or_gt_of_ne hval with h|h
    · exact e _ _ ((valid_iff ..).mpr ⟨h,hm,test P hP,test Q hQ⟩)
    · exact e _ _ ((valid_iff ..).mpr ⟨h,hm,test Q hQ,test P hP⟩)

theorem end_to_end (hp : 41 ≤ p) (hs : smooth a) :
    ∃ r l m, select a = some (r,l,m) ∧ l.val < r.val ∧ m ≠ 0 ∧
      ∀ (k : ℕ) (M : Level p k), reduce p k M = m →
        ∀ (v : Level p k → ℤ) z, checked a M (point a m l) (point a m r) v = some z ↔
          pairMap (reduce p k) z = a ∧ coordinates p k z (-M,1) = v := by
  obtain ⟨⟨r,l,m⟩,hw⟩ := finds hp hs
  obtain ⟨hlt,hm,hl,hr⟩ := (valid_iff r l m).mp (List.find?_some hw)
  refine ⟨r,l,m,hw,hlt,hm,?_⟩
  intro k M e v z
  have h₅ : 5 ≤ p := by omega
  apply checked_iff h₅ hs
  · rw [e];exact (iff_point h₅ hm).mp hl
  · rw [e];exact (iff_point h₅ hm).mp hr
  · exact fun h => hlt.ne (congrArg ZMod.val h)

theorem basis_iff {k : ℕ} (c d : Level p k × Level p k) (v : Level p k → ℤ)
    (hz : ∀ t, (p^(k+2)).totient ≤ t.val → v t = 0) :
    coordinates p k c d = v ↔ harmonic c d = amplitude v := by
  rw [← coordinates_evaluate p k c d]
  refine ⟨fun e => congrArg _ e,fun h => ?_⟩
  apply sub_eq_zero.mp
  funext t
  exact coordinate_unique _ ((amplitude_sub _ _).trans (sub_eq_zero.mpr h))
    (fun x hx => by simp [coordinates,last_eq p k hx,hz x hx]) t

/-- The full acquisition contract. Selection precedes the depth, slope
extension and answer. A zero-padded dense basis is the input encoding. -/
theorem acquisition (hp : 41 ≤ p) (hs : smooth a) :
    ∃ r l m, select a = some (r,l,m) ∧ l.val < r.val ∧ m ≠ 0 ∧
      ∀ (k : ℕ) (M : Level p k), reduce p k M = m →
        ∀ v : Level p k → ℤ, (∀ t, (p^(k+2)).totient ≤ t.val → v t = 0) →
          ∀ z, checked a M (point a m l) (point a m r) v = some z ↔
            pairMap (reduce p k) z = a ∧ harmonic z (-M,1) = amplitude v := by
  obtain ⟨r,l,m,hs',hlt,hm,h⟩ := end_to_end hp hs
  exact ⟨r,l,m,hs',hlt,hm,fun k M he v hz z => by
    rw [h k M he v z,basis_iff _ _ _ hz]⟩

end CubicLifts.Search
