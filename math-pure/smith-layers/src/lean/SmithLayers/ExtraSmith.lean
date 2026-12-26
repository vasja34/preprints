module

public import SmithLayers.Certificate

@[expose] public section

noncomputable section
namespace SmithLayers.Extra
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Integral SmithLayers.Measure SmithLayers.Weighted Finset
open scoped ENNReal

variable {G : Type} [AddCommGroup G]

def tau (m : ℕ) (y w : G) := (m.gcdA 10) • y + (m.gcdB 10) • w

theorem pair_iff (m : ℕ) (cop : m.Coprime 10) (y w : G) :
    ((30:ℕ) • y = 0 ∧ (20:ℕ) • y + m • w = 0) ↔
      (10:ℕ) • y - m • w = 0 ∧ (30*m) • tau m y w = 0 := by
  constructor
  · intro h
    obtain ⟨v,⟨s,t,r⟩,_⟩ := (Five.cyclic_block m cop y w).mp h
    rw [s,t,tau,Five.split_ten m cop,smul_comm (10:ℕ) m,sub_self]
    exact ⟨rfl,r⟩
  rintro ⟨e,f⟩
  have u := sub_eq_zero.mp e
  have a : y = m • tau m y w := by
    unfold tau
    rw [smul_add,smul_comm m (m.gcdA 10),smul_comm m (m.gcdB 10),← u,
      Five.split_ten m cop]
  have b : w = (10:ℕ) • tau m y w := by
    unfold tau
    rw [smul_add,smul_comm (10:ℕ) (m.gcdA 10),smul_comm (10:ℕ) (m.gcdB 10),u,
      Five.split_ten m cop]
  exact (Five.cyclic_block m cop y w).mpr ⟨_,⟨a,b,f⟩,fun v t => by
    rw [tau,t.1,t.2.1,Five.split_ten m cop]⟩

def motion (c : ℤ) (m : ℕ) (G : Type) [AddCommGroup G] (x : Tails Unit → G) :
    Fin 4 → G :=
  let w := x (.inr ())
  let y := x (.inl 1) + c • w
  ![(10:ℕ) • y - m • w, x (.inl 0),y + x (.inl 2),tau m y w]

theorem motion_natural (c : ℤ) (m : ℕ) : Natural (motion c m) := by
  intro G H _ _ f x i
  fin_cases i <;> simp [motion,tau]

theorem motion_bijective (c : ℤ) (m : ℕ) (cop : m.Coprime 10) :
    Function.Bijective (motion c m ℤ) := by
  let u := m.gcdA 10
  let v := m.gcdB 10
  have e : (m:ℤ)*u + 10*v = 1 := by
    simpa only [cop.gcd_eq_one,Int.natCast_one,Nat.cast_ofNat] using
      (Nat.gcd_eq_gcd_ab m 10).symm
  unfold u v at e
  let inv := fun x : Fin 4 → ℤ =>
    let y := v * x 0 + m * x 3
    let w := -u * x 0 + 10 * x 3
    Sum.elim ![x 1,y - c*w,x 2 - y] (fun _ : Unit => w)
  refine Function.bijective_iff_has_inverse.mpr ⟨inv,?_,?_⟩
  · intro x
    funext i
    rcases i with i|⟨⟩
    · fin_cases i <;> simp [motion,inv,tau,u,v] <;>
        first | linear_combination -(x (.inl 1) + c*x (.inr ())) * e | linear_combination x (.inl 1) * e
    · simp [motion,inv,tau,u,v]
      linear_combination x (.inr ()) * e
  · intro x
    funext i
    fin_cases i <;> simp [motion,inv,tau,u,v] <;>
      first | linear_combination x 0 * e | linear_combination x 3 * e



def factors (a : ℕ) : Fin 4 → ℤ := ![1,5,5,(90:ℤ)*3^a]

theorem list_sorted (a : ℕ) (i j : Fin 4) (u : i ≤ j) : factors a i ∣ factors a j := by
  have h : (5 : ℤ) ∣ 90*3^a := dvd_mul_of_dvd_left (by decide) _
  fin_cases i <;> fin_cases j <;> simp_all [factors]

theorem factors_ordered (a : ℕ) : OrderedFactors (factors a) := by
  constructor
  · intro i
    fin_cases i <;> simp [factors]
  intro i j
  exact (le_total i j).imp (list_sorted a i j) (list_sorted a j i)

theorem affine_smith (c : ℤ) (a : ℕ) : Smith (panel 4 (affine c a)) (factors a) := by
  have h : (3^(a+1) : ℕ).Coprime 10 :=
    ((by decide : Nat.Coprime 10 3).pow_right (a+1)).symm
  refine ⟨Reform.rectangular ((motion_natural c _).reform (motion_bijective c _ h) ?_),
    factors_ordered _⟩
  intro G _ x
  have ac := affine_conditions c a x
  dsimp only at ac
  rw [ac,diagonal,funext_iff]
  let y := x (.inl 1) + c • x (.inr ())
  have p := pair_iff _ h y (x (.inr ()))
  have t : ∀ g : G, (90 * (3:ℤ)^a) • g = (30*(3:ℕ)^(a+1)) • g := by
    intro g
    rw [show 90 * (3:ℤ)^a = Nat.cast (30*(3:ℕ)^(a+1)) by push_cast; ring,natCast_zsmul]
  simp [Fin.forall_fin_succ,motion,factors,t]
  norm_cast
  simp only [y,smul_add] at p
  constructor
  · rintro ⟨r,s,t',w⟩
    exact ⟨(p.mp ⟨s,w⟩).1,r,t',(p.mp ⟨s,w⟩).2⟩
  rintro ⟨r,s,t',w⟩
  exact ⟨s,(p.mpr ⟨r,w⟩).1,t',(p.mpr ⟨r,w⟩).2⟩

theorem pair_smith : Smith (panel 4 pairs) (factors 0) := by
  rw [show pairs = affine 0 0 by funext i j; simp [affine,pairs]]
  exact affine_smith _ _

def long (a : ℕ) := padded (Pivots 4) (FreeTags 4) (factors a)

theorem enlarged (c : ℤ) (a : ℕ) : Smith (cut 4 (affine c a)) (long a) :=
  augmented_smith 4 _ (affine_smith c a)

theorem with_pairs : Smith (cut 4 pairs) (long 0) :=
  augmented_smith 4 _ pair_smith


end SmithLayers.Extra
