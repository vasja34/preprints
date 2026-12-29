module

public import CommonBounds.CoreLoss
public import CommonBounds.Asymmetric
public import CommonBounds.Aliases

/-! # Sharp global error orders from one observed value -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Pulse

def ErrorOrder (x y α : ℝ) : Prop := ∃ c C e : ℝ, 0 < c ∧ 0 < C ∧ 0 < e ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ e →
    (∀ ⦃B⦄, SquareCover B → excess B x y ≤ ε → WholeBudget B (C*ε^α)) ∧
    ∃ B, SquareCover B ∧ excess B x y ≤ ε ∧ SomeGap B (c*ε^α)

variable {x y α c C e : ℝ} {n : ℕ}

theorem order_by_scale (k : n ≠ 0) (a : 0 < C)
    (upper : ∀ ⦃h⦄, 0 < h → h ≤ 1 → ∀ ⦃B⦄, SquareCover B →
      excess B x y ≤ h^n → WholeBudget B (C*h^2))
    (lower : ∀ ⦃h⦄, 0 < h → h ≤ 1/8 → ∃ B, SquareCover B ∧ excess B x y ≤ h^n ∧
      SomeGap B (factor*h^2/256)) : ErrorOrder x y (2/n) := by
  refine ⟨factor/256,C,(1/8)^n,div_pos factor_pos (by norm_num),a,by positivity,?_⟩
  intro ε i j
  let h := ε^((n : ℝ)⁻¹)
  have u : 0 < h := Real.rpow_pos_of_pos i _
  have t : h^n = ε := Real.rpow_inv_natCast_pow i.le k
  have v : h ≤ 1/8 := (pow_le_pow_iff_left₀ u.le (by norm_num) k).mp (t.le.trans j)
  have s : ε^((2:ℝ)/n) = h^2 := by
    unfold h
    rw [← Real.rpow_mul_natCast i.le,div_eq_mul_inv]
    norm_num [mul_comm]
  rw [s]
  refine ⟨fun _ g w => upper u (by linarith) g (w.trans_eq t.symm),?_⟩
  rw [show factor/256*h^2 = factor*h^2/256 by ring,← t]
  exact lower u v

theorem ErrorOrder.flip (k : ErrorOrder x y α) : ErrorOrder y x α := by
  obtain ⟨a,b,t,i,j,l,q⟩ := k
  refine ⟨a,b,t,i,j,l,?_⟩
  intro ε p r
  obtain ⟨v,B,f,w,u,z,d,g,n⟩ := q ε p r
  constructor
  · intro D h s u z m o
    rw [← excess_flip] at s ⊢
    exact v h.flip s o m
  exact ⟨_,f.flip,(excess_flip y x).le.trans w,z,u,g,d,by rw [excess_flip]; exact n⟩

theorem ErrorOrder.reflect (k : ErrorOrder x y α) (i : UnitPt x) (j : UnitPt y) :
    ErrorOrder (1-x) (1-y) α := by
  obtain ⟨a,b,t,l,m,n,q⟩ := k
  refine ⟨a,b,t,l,m,n,?_⟩
  intro ε p r
  obtain ⟨v,B,f,w,u⟩ := q ε p r
  constructor
  · intro D h s x' y' u' z'
    have d := excess_reflect (B := D) i.reflect j.reflect
    rw [sub_sub_cancel,sub_sub_cancel] at d
    rw [← excess_reflect u' z']
    exact v h.reflect (d.le.trans s) u'.reflect z'.reflect
  exact ⟨_,f.reflect,(excess_reflect i j).le.trans w,gap_reverse u⟩

theorem interior_order (i : Inside x) (j : Inside y) : ErrorOrder x y (2/3) := by
  have a := i.factor
  have b := j.factor
  have z : 0 < stripFactor (chordFactor x*chordFactor y) := by unfold stripFactor; positivity
  apply order_by_scale (n := 3) (by decide) z
  · exact fun _ l r _ k => k.interior_loss i j l r
  intro h l r
  obtain ⟨B,k,m,g⟩ := inside_example l r
  have s : factor ≤ 1 := by unfold factor; linarith only [tilt_le]
  exact ⟨B,k,(m i.in_core j.in_core).trans (mul_le_of_le_one_left (by positivity) s),g⟩

theorem left_edge_order (j : Inside y) : ErrorOrder (3/8) y (1/3) := by
  have a := j.factor
  have z : 0 < stripFactor (2*edgeFactor (chordFactor y)) := by
    unfold stripFactor edgeFactor
    positivity
  rw [show (1:ℝ)/3 = 2/(↑(6 : ℕ) : ℝ) by norm_num]
  apply order_by_scale (by decide) z
  · exact fun _ l r _ k => k.edge_loss j l r
  intro h l r
  obtain ⟨B,k,_,w,g⟩ := boundary_example l r
  exact ⟨B,k,w j.in_core,g⟩

theorem vertex_order : ErrorOrder (3/8) (3/8) (2/9) := by
  have z : 0 < stripFactor (2*edgeFactor (stripFactor 1)) := by norm_num [edgeFactor,stripFactor]
  apply order_by_scale (n := 9) (by decide) z
  · exact fun _ l r _ k => k.vertex_loss l r
  intro h l r
  obtain ⟨B,k,w,_,g⟩ := boundary_example l r
  exact ⟨B,k,w,g⟩

theorem exterior_order (i : UnitPt x) (j : UnitPt y) (e : ¬ CentralTest x y) :
    ErrorOrder x y 0 := by
  obtain ⟨c,_,b,d,_⟩ := independent_covers i j e
  obtain ⟨t,l,r⟩ := exists_between b
  obtain ⟨g,f,w⟩ := d ⟨t,l,r⟩
  refine ⟨excess (continuationAt t) (3/8) (3/8),1,1,sub_pos.mpr w,one_pos,one_pos,?_⟩
  intro ε p _
  rw [Real.rpow_zero,one_mul,mul_one]
  constructor
  · intro B k _ u v m n
    exact (sub_le_self _ (global_least.1.nonneg m n)).trans ((k.1.le_x m n).trans m.2)
  have z : UnitPt (3/8) := by constructor <;> norm_num
  exact ⟨_,g,(sub_eq_zero.mpr f).le.trans p.le,_,_,z,z,le_rfl⟩

def OpenEdge (x y : ℝ) : Prop :=
  ((x = 3/8 ∨ x = 5/8) ∧ Inside y) ∨ (Inside x ∧ (y = 3/8 ∨ y = 5/8))

def DiagonalVertex (x y : ℝ) : Prop :=
  (x = 3/8 ∧ y = 3/8) ∨ (x = 5/8 ∧ y = 5/8)

theorem right_order (j : Inside y) : ErrorOrder (5/8) y (1/3) := by
  have u : UnitPt (3/8) := by constructor <;> norm_num
  have r := (left_edge_order j.mirror).reflect u j.in_core.unit.reflect
  rwa [show (1:ℝ)-3/8=5/8 by norm_num,sub_sub_cancel] at r

theorem open_edge_order (j : OpenEdge x y) : ErrorOrder x y (1/3) := by
  rcases j with ⟨rfl|rfl,j⟩|⟨i,rfl|rfl⟩
  · exact left_edge_order j
  · exact right_order j
  · exact (left_edge_order i).flip
  exact (right_order i).flip

theorem diagonal_vertex_order (i : DiagonalVertex x y) : ErrorOrder x y (2/9) := by
  rcases i with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact vertex_order
  have u : UnitPt (3/8) := by constructor <;> norm_num
  have r := vertex_order.reflect u u
  rwa [show (1:ℝ)-3/8=5/8 by norm_num] at r

def observations (x y ε : ℝ) : Set ℝ :=
  {v | ∃ B, SquareCover B ∧ excess B x y ≤ ε ∧ ∃ a b, UnitPt a ∧ UnitPt b ∧ v = excess B a b}

def worstLoss (x y ε : ℝ) := sSup (observations x y ε)

def SharpExponent (x y α : ℝ) : Prop := ∃ c C e : ℝ, 0 < c ∧ 0 < C ∧ 0 < e ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ e → c*ε^α ≤ worstLoss x y ε ∧ worstLoss x y ε ≤ C*ε^α

theorem ErrorOrder.sharp (q : ErrorOrder x y α) : SharpExponent x y α := by
  obtain ⟨c,C,e,i,j,k,r⟩ := q
  refine ⟨c,C,e,i,j,k,?_⟩
  intro ε l u
  obtain ⟨b,B,g,w,a,d,m,n,v⟩ := r ε l u
  have e : excess B a d ∈ observations x y ε := ⟨B,g,w,a,d,m,n,rfl⟩
  have high : ∀ z ∈ observations x y ε, z ≤ C*ε^α := by
    rintro _ ⟨F,f,t,_,_,o,p,rfl⟩
    exact b f t o p
  exact ⟨v.trans (le_csSup ⟨_,fun _ => high _⟩ e),csSup_le ⟨_,e⟩ high⟩

theorem sharp_orders (i : UnitPt x) (j : UnitPt y) :
    (Inside x → Inside y → SharpExponent x y (2/3)) ∧
    (OpenEdge x y → SharpExponent x y (1/3)) ∧
    (DiagonalVertex x y → SharpExponent x y (2/9)) ∧
    (¬ CentralTest x y → SharpExponent x y 0) :=
  ⟨fun l r => (interior_order l r).sharp,fun k => (open_edge_order k).sharp,
    fun k => (diagonal_vertex_order k).sharp,fun k => (exterior_order i j k).sharp⟩

theorem central_cases : CentralTest x y ↔ (Inside x ∧ Inside y) ∨ OpenEdge x y ∨ DiagonalVertex x y := by
  unfold CentralTest InCore OpenEdge DiagonalVertex Inside
  grind

end CommonBounds
