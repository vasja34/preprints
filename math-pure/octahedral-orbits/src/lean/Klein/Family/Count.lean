import Klein.Family.Fixed

/-! The only possible order divisible by 24 when all stabilizers are
counted by an action with two fixed points per nonidentity and no small orbit. -/
namespace Klein.Family
open MulAction Finset
set_option maxHeartbeats 1200000

theorem factor_step {b a k : ℕ} (dv : a ∣ b) (lb : k*a < b) : (k+1)*a ≤ b := by
  obtain ⟨m,hm⟩ := dv
  have e : k < m := Nat.lt_of_mul_lt_mul_right (by rw [mul_comm m,← hm]; exact lb)
  exact (Nat.mul_le_mul_right a e).trans_eq ((mul_comm _ _).trans hm.symm)

theorem special_size {b z : ℕ} (mo : 24 ∣ b) (bg : 24 ≤ b) (zd : z ∣ b)
    (eq : 6*z = b+12) : b = 24 := by
  have a : b ≤ 5*z := by
    by_contra! bad
    have := factor_step zd bad
    omega
  have h : b ≤ 60 := by omega
  have hi : b = 24 ∨ b = 48 := by omega
  rcases hi with e|e
  · exact e
  subst b
  have m : z = 10 := by omega
  subst z
  exact False.elim ((by decide : ¬10 ∣ 48) zd)

theorem two_sizes {b y z : ℕ} (mo : 24 ∣ b) (bg : 24 ≤ b) (yd : y ∣ b) (zd : z ∣ b)
    (yl : 3 ≤ y) (zl : 3 ≤ z) 
    (eq : 2*(y+z) = b+4) : b = 24 := by
  have a := factor_step yd (by omega : 2*y < b)
  have c := factor_step zd (by omega : 2*z < b)
  by_cases k : 3*y = b
  · exact special_size mo bg zd (by omega)
  by_cases l : 3*z = b
  · exact special_size mo bg yd (by omega)
  have := factor_step yd (by omega : 3*y < b)
  have := factor_step zd (by omega : 3*z < b)
  omega

theorem three_sizes {b x y z : ℕ} (mo : 24 ∣ b) (bg : 24 ≤ b)
    (xd : x ∣ b) (yd : y ∣ b) (zd : z ∣ b)
    (xl : 3 ≤ x) (yl : 3 ≤ y) (zl : 3 ≤ z)
    (xh : x < b) (yh : y < b) (zh : z < b)
    (eq : b-x + (b-y) + (b-z) = 2*(b-1)) : b = 24 := by
  have a := factor_step xd (by omega : 1*x < b)
  have d := factor_step yd (by omega : 1*y < b)
  have c := factor_step zd (by omega : 1*z < b)
  by_cases k : 2*x = b
  · exact two_sizes mo bg yd zd yl zl (by omega)
  by_cases l : 2*y = b
  · exact two_sizes mo bg xd zd xl zl (by omega)
  by_cases m : 2*z = b
  · exact two_sizes mo bg xd yd xl yl (by omega)
  have := factor_step xd (by omega : 2*x < b)
  have := factor_step yd (by omega : 2*y < b)
  have := factor_step zd (by omega : 2*z < b)
  omega

theorem sum_sizes {b : ℕ} (mo : 24 ∣ b) (bg : 24 ≤ b) {T : Type} (s : Finset T)
    (n : T → ℕ) (d : ∀ x ∈ s, n x ∣ b) (l : ∀ x ∈ s, 3 ≤ n x)
    (h : ∀ x ∈ s, n x < b) (eq : ∑ x ∈ s, (b - n x) = 2*(b-1)) : b = 24 := by
  classical
  have lo : 3 ≤ s.card := by
    by_contra! k
    have t := Finset.sum_le_sum (s:=s) (f:=fun x => b - n x) (g:=fun _ => b - 3)
      (fun x hx => Nat.sub_le_sub_left (l x hx) b)
    rw [eq,Finset.sum_const,smul_eq_mul] at t
    have := Nat.mul_le_mul_right (b-3) (show s.card ≤ 2 by omega)
    omega
  have hi : s.card ≤ 3 := by
    by_contra! k
    have t := Finset.sum_le_sum (s:=s) (f:=fun _ => b) (g:=fun x => 2*(b - n x))
      (fun x hx => by
        have := factor_step (d x hx) (by simpa using h x hx : 1*n x < b)
        omega)
    rw [← Finset.mul_sum,eq,Finset.sum_const,smul_eq_mul] at t
    have := Nat.mul_le_mul_right b (show 4 ≤ s.card by omega)
    omega
  obtain ⟨x,y,z,xy,xz,yz,e⟩ := Finset.card_eq_three.mp (le_antisymm hi lo)
  subst s
  rw [Finset.sum_insert (by simp [xy,xz]),Finset.sum_insert (by simp [yz]),Finset.sum_singleton,
    ← add_assoc] at eq
  exact three_sizes mo bg (d x (by simp)) (d y (by simp)) (d z (by simp))
    (l x (by simp)) (l y (by simp)) (l z (by simp))
    (h x (by simp)) (h y (by simp)) (h z (by simp)) eq

theorem count_two (B Y : Type) [Group B] [MulAction B Y] [Finite B] [Finite Y]
    (mo : 24 ∣ Nat.card B) (bg : 24 ≤ Nat.card B)
    (sz : ∀ y : Y, 3 ≤ Nat.card (orbit B y))
    (fx : ∀ g : B, g ≠ 1 → Nat.card (fixedBy Y g) = 2) : Nat.card B = 24 := by
  classical
  let Ω := orbitRel.Quotient B Y
  let n : Ω → ℕ := fun t => Nat.card (orbit B t.out)
  let b := Nat.card B
  have m (t : Ω) : n t ∣ b :=
    ⟨Nat.card (stabilizer B t.out),by
      rw [← Nat.card_prod]
      exact (Nat.card_congr (orbitProdStabilizerEquivGroup B t.out)).symm⟩
  let := Fintype.ofFinite B
  let := Fintype.ofFinite Ω
  have u : ∑ t : Ω, n t = Nat.card Y := by
    have t := Nat.card_congr (selfEquivSigmaOrbits B Y)
    rw [Nat.card_sigma] at t
    exact t.symm
  have v : 2*(b-1) + Nat.card Y = Nat.card Ω * b := by
    have w := Nat.card_congr (sigmaFixedByEquivOrbitsProdGroup B Y)
    rw [Nat.card_sigma,Nat.card_prod,← Finset.sum_erase_add _ _ (Finset.mem_univ (1:B))] at w
    have e : fixedBy Y (1:B) = Set.univ := by ext; simp
    rw [e,Nat.card_congr (Equiv.Set.univ Y),Finset.sum_congr (s₂:=univ.erase (1:B)) rfl
      (g:=fun _ => (2:ℕ)) (fun g hg => fx g (mem_erase.mp hg).1),
      Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem (mem_univ _),
      Finset.card_univ,← Nat.card_eq_fintype_card,mul_comm (_ - 1)] at w
    exact w
  have le (t : Ω) : n t ≤ b := Nat.le_of_dvd (by omega) (m t)
  apply sum_sizes mo bg (univ.filter (fun t => n t < b)) n (fun t _ => m t)
    (fun t _ => sz t.out) (fun _ h => (mem_filter.mp h).2)
  change ∑ t ∈ univ.filter (fun t => n t < b), (b - n t) = 2*(b-1)
  rw [Finset.sum_filter_of_ne (fun t _ a => Nat.lt_of_sub_ne_zero a),
    Finset.sum_tsub_distrib _ (fun t _ => le t),u,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,← Nat.card_eq_fintype_card,← v,Nat.add_sub_cancel]

end Klein.Family

