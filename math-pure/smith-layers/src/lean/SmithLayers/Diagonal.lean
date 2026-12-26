module

public import SmithLayers.Pascal
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Abel

/- Test integral column relations against an arbitrary abelian group.
   The third generator is evaluated at -z. Write n = r-1, h = r-d, k = d-j. -/
@[expose] public section
namespace SmithLayers
open Pascal
variable {G : Type*} [AddCommGroup G] {x y z : G} {n : ℕ}

def eps (n : ℕ) := Nat.gcd (content n) 2

def mult (n h : ℕ) := (2*(n+1)).choose (n+1-h)

def topRow (n h : ℕ) (x y z : G) : Prop :=
  (n+1).choose h • x + mult n h • y = (mult n h * (n+h).choose h) • z

def lowRow (n h k : ℕ) (y z : G) : Prop :=
  (n+1+h+k).choose k • y = (h+k).choose k • y +
    ((n+h).choose h * (n+h+k).choose (k-1)) • z

def relations (n : ℕ) (x y z : G) : Prop :=
  (∀ h, 0 < h → h ≤ n → topRow n h x y z) ∧
  (∀ h k, 0 < h → 0 < k → h+k ≤ n → lowRow n h k y z)

theorem content_divides {a : ℕ} (h : 2 ≤ a) : content a ∣ a := by
  have s : content a ∣ a.choose 1 := Finset.gcd_dvd (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)
  simpa using s

theorem eps_coprime (hn : 3 ≤ n) : (content (n+1)).Coprime (eps n) := by
  have e : n.Coprime (n+1) := Nat.coprime_self_add_right.mpr (by simp)
  exact e.symm.of_dvd (content_divides (by omega))
    (dvd_trans (Nat.gcd_dvd_left _ _) (content_divides (by omega)))

theorem adjacent (H : relations n x y z) {h : ℕ} (hp : 0 < h) (hl : h < n) :
    (n+1) • y = (n+h).choose h • z := by
  have v := H.2 h 1 hp (by decide) hl
  simp only [lowRow, Nat.choose_one_right, Nat.sub_self, Nat.choose_zero_right, mul_one] at v
  rw [show n+1+h+1=h+1+(n+1) by omega, add_nsmul] at v
  exact add_left_cancel v

theorem extreme (hn : 3 ≤ n) (H : relations n x y z) :
    outer n (addOrderOf z) := by
  have a := H.1 n (by omega) le_rfl
  have b := H.1 1 (by decide) (by omega)
  simp only [topRow, mult, show n+1-n=1 by omega, Nat.add_sub_cancel, Nat.choose_one_right,
    Nat.choose_symm_of_eq_add (show n+1=n+1 by rfl)] at a b
  have t := adjacent H (h:=1) (by decide) (by omega)
  rw [Nat.choose_one_right] at t
  have e (j : ℕ) : (n+1) • j • y = (n+1) • j • z := by
    rw [← mul_smul, Nat.mul_comm, mul_smul, t, ← mul_smul, Nat.mul_comm, mul_smul]
  apply nsmul_eq_nsmul_iff_modEq.mp
  rw [mul_smul (n+1), mul_smul (n+1) (2*(n+1)+_), add_smul (2*(n+1)*_), add_smul (2*(n+1)), smul_add, smul_add]
  rw [← a, ← b, smul_add, smul_add, e, e]
  abel

theorem last_coordinate (hn : 3 ≤ n) (H : relations n x y z) :
    addOrderOf z ∣ content (n+1) * eps n := by
  apply vertical hn _ (extreme hn H)
  intro t ht he
  have v := adjacent H (h:=1) (by decide) (by omega)
  rw [Nat.choose_one_right] at v
  exact nsmul_eq_nsmul_iff_modEq.mp ((adjacent H ht he).symm.trans v)

theorem top_multiple (hn : 3 ≤ n) {h : ℕ} (hp : 0 < h) (hl : h ≤ n) :
    content (n+1) ∣ mult n h := by
  have e := row_mod (n:=n+1) (a:=n+1) (k:=n+1-h) (by omega) (dvd_refl _)
  rw [← two_mul] at e
  exact Nat.modEq_zero_iff_dvd.mp (e.trans (Nat.modEq_zero_iff_dvd.mpr
    (Finset.gcd_dvd (Finset.mem_Icc.mpr ⟨by omega,by omega⟩))))

theorem contact_multiple {h : ℕ} (hp : 0 < h) (hl : h ≤ n) :
    content (n+1) ∣ (n+h).choose h := by
  have e := row_mod (n:=n+1) (a:=h-1) (k:=h) (by omega) (dvd_refl _)
  rw [show n+1+(h-1)=n+h by omega, Nat.choose_eq_zero_of_lt (show h-1<h by omega)] at e
  exact Nat.modEq_zero_iff_dvd.mp e

theorem low_cancel (hn : 3 ≤ n) {h k : ℕ} (hp : 0 < h) (kp : 0 < k)
    (hl : h+k ≤ n) (hz : addOrderOf z ∣ content (n+1) * eps n) :
    lowRow n h k z z := by
  unfold lowRow
  rw [← add_nsmul, nsmul_eq_nsmul_iff_modEq]
  apply Nat.ModEq.of_dvd hz
  apply (Nat.modEq_and_modEq_iff_modEq_mul (eps_coprime hn)).mp
  constructor
  · have a := row_mod (n:=n+1) (a:=h+k) (k:=k) (by omega) (dvd_refl _)
    rw [← Nat.add_assoc] at a
    have b := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left
      (contact_multiple hp (show h ≤ n by omega)) ((n+h+k).choose (k-1)))
    exact (a.trans (by simpa using (b.symm.add_left ((h+k).choose k))))
  · exact (nonempty_mod (Nat.gcd_dvd_left (content n) 2) kp hl (by omega))

theorem top_cancel (hn : 3 ≤ n) {h : ℕ} (hp : 0 < h) (hl : h ≤ n)
    (hz : addOrderOf z ∣ content (n+1) * eps n) :
    mult n h • z = (mult n h * (n+h).choose h) • z := by
  rw [nsmul_eq_nsmul_iff_modEq]
  apply Nat.ModEq.of_dvd hz
  apply (Nat.modEq_and_modEq_iff_modEq_mul (eps_coprime hn)).mp
  constructor
  · have t := top_multiple hn hp hl
    exact (Nat.modEq_zero_iff_dvd.mpr t).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left t _)).symm
  · by_cases e : h = n
    · subst h
      have t : eps n ∣ mult n n := by
        rw [mult,show n+1-n=1 by omega,Nat.choose_one_right]
        exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
      exact (Nat.modEq_zero_iff_dvd.mpr t).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left t _)).symm
    · have v := row_mod (n:=n) (a:=h) (k:=h) (by omega) (Nat.gcd_dvd_left (content n) 2)
      rw [Nat.choose_self] at v
      simpa [eps] using v.symm.mul_left (mult n h)

theorem lower_iff (hn : 3 ≤ n) {h k : ℕ} (hp : 0 < h) (kp : 0 < k)
    (hl : h+k ≤ n) (hz : addOrderOf z ∣ content (n+1) * eps n) :
    lowRow n h k y z ↔
      (n+1+(h+k)).choose k ≡ (h+k).choose k [MOD addOrderOf (y-z)] := by
  have e := low_cancel hn hp kp hl hz
  unfold lowRow at *
  rw [← nsmul_eq_nsmul_iff_modEq, ← Nat.add_assoc, smul_sub, smul_sub, e]
  constructor
  · intro a
    rw [a]
    abel
  · intro a
    apply sub_left_injective (b:=(h+k).choose k • z +
      ((n+h).choose h * (n+h+k).choose (k-1)) • z)
    dsimp only
    rw [a]
    abel

theorem first_iff (hn : 3 ≤ n) {h : ℕ} (hp : 0 < h) (hl : h ≤ n)
    (hz : addOrderOf z ∣ content (n+1) * eps n)
    (hy : addOrderOf (y-z) ∣ content (n+1)) :
    topRow n h x y z ↔ addOrderOf x ∣ (n+1).choose h := by
  have b := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_trans hy (top_multiple hn hp hl))
  rw [smul_sub, sub_eq_zero] at b
  rw [topRow, b, ← top_cancel hn hp hl hz, addOrderOf_dvd_iff_nsmul_eq_zero]
  exact add_eq_right

/-- The entire residual system, on every additive group, in unimodular coordinates. -/
theorem smith_layers (hn : 3 ≤ n) :
    relations n x y z ↔ content (n+1) • x = 0 ∧ content (n+1) • (y-z) = 0 ∧
      (content (n+1) * eps n) • z = 0 := by
  simp only [← addOrderOf_dvd_iff_nsmul_eq_zero]
  constructor
  · intro H
    have hz := last_coordinate hn H
    have hy : addOrderOf (y-z) ∣ content (n+1) := by
      apply second_projection hn
      intro k kp kl
      exact (lower_iff hn (by decide : 0 < 1) kp (by omega) hz).mp
        (H.2 1 k (by decide) kp (by omega))
    refine ⟨Finset.dvd_gcd ?_,hy,hz⟩
    intro h hh
    rw [Finset.mem_Icc] at hh
    exact (first_iff hn hh.1 (by omega) hz hy).mp (H.1 h hh.1 (by omega))
  · rintro ⟨hx,hy,hz⟩
    constructor
    · intro h hp hl
      apply (first_iff hn hp hl hz hy).mpr
      exact dvd_trans hx (Finset.gcd_dvd (Finset.mem_Icc.mpr ⟨hp,by omega⟩))
    · intro h k hp kp hl
      exact (lower_iff hn hp kp hl hz).mpr (row_mod (by omega) hy)

end SmithLayers
