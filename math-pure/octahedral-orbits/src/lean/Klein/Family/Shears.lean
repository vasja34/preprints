import Klein.Family.BigIndex

/-! Small index forces the projective images of every determinant-one matrix. -/
namespace Klein.Family
open Matrix Q
set_option maxHeartbeats 1000000
variable {p : ℕ} [Fact p.Prime]

def covered (C : Subgroup (G p)) (a : M p) :=
  ∃ x : L p, x.val = a ∧ ProjGenLinGroup.mk x ∈ C

variable {C : Subgroup (G p)}

theorem covered.mul {a b : M p} (u : covered C a) (v : covered C b) : covered C (a*b) := by
  obtain ⟨x,rfl,hx⟩ := u
  obtain ⟨y,rfl,hy⟩ := v
  exact ⟨x*y,rfl,by rw [map_mul]; exact C.mul_mem hx hy⟩

theorem covered_of_pow (lt : C.index < p) (a : M p) (ha : a.det = 1) (e : a^p = 1) :
    covered C a := by
  let x := GeneralLinearGroup.mkOfDetNeZero a (ha ▸ (one_ne_zero : (1:F p) ≠ 0))
  have u : x^p = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact e)
  exact ⟨x,rfl,torsion_in lt _ (by rw [← map_pow,u,map_one])⟩

def up (x : F p) : M p := !![1,x;0,1]
def lo (x : F p) : M p := !![1,0;x,1]

theorem up_add (x y : F p) : up x * up y = up (x+y) := by simp [up,add_comm]
theorem lo_add (x y : F p) : lo x * lo y = lo (x+y) := by simp [lo]
theorem up_zero : up (0:F p) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [up]
theorem lo_zero : lo (0:F p) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lo]

theorem cov_up (lt : C.index < p) (x : F p) : covered C (up x) := by
  have h (n : ℕ) : up x ^ n = up ((n:F p)*x) := by
    induction n with
    | zero => simp [up_zero]
    | succ n e => simp [pow_succ,e,up_add,add_mul]
  apply covered_of_pow lt _ (by simp [det_fin_two,up])
  rw [h,ZMod.natCast_self,zero_mul,up_zero]

theorem cov_lo (lt : C.index < p) (x : F p) : covered C (lo x) := by
  have h (n : ℕ) : lo x ^ n = lo ((n:F p)*x) := by
    induction n with
    | zero => simp [lo_zero]
    | succ n e => simp [pow_succ,e,lo_add,add_mul]
  apply covered_of_pow lt _ (by simp [det_fin_two,lo])
  rw [h,ZMod.natCast_self,zero_mul,lo_zero]

theorem decomposition (a b c d : F p) (h : a*d-b*c = 1) (nc : c ≠ 0) :
    !![a,b;c,d] = up ((a-1)/c) * lo c * up ((d-1)/c) := by
  rw [up,lo,up,mul_fin_two,mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> first | ring1 | linear_combination -h

theorem cov_open (lt : C.index < p) (a : M p) (d : a.det = 1) (c : a 1 0 ≠ 0) :
    covered C a := by
  rw [det_fin_two] at d
  rw [eta_fin_two a,decomposition _ _ _ _ d c]
  exact ((cov_up lt _).mul (cov_lo lt _)).mul (cov_up lt _)

theorem cov_sl (lt : C.index < p) (a : M p) (d : a.det = 1) : covered C a := by
  by_cases c : a 1 0 = 0
  · have n : a 0 0 ≠ 0 := by
      intro k
      simp [det_fin_two,k,c] at d
    have b : covered C (lo 1 * a) := by
      apply cov_open lt
      · rw [det_mul,d,mul_one]; simp [det_fin_two,lo]
      · simpa [Matrix.mul_apply,Fin.sum_univ_two,lo,c] using n
    simpa only [← mul_assoc,lo_add,neg_add_cancel,lo_zero,one_mul] using (cov_lo lt (-1)).mul b
  · exact cov_open lt a d c

theorem cov_square (lt : C.index < p) {g : G p} {x : V p} (r : Rep g x) (s : IsSquare x.N) :
    g ∈ C := by
  obtain ⟨a,ha⟩ := (isSquare_iff_exists_sq _).mp s
  have n : a ≠ 0 := by
    intro k
    exact r.ne (by rw [ha,k]; simp)
  have u := r.scale (inv_ne_zero n)
  obtain ⟨A,hA,uA⟩ := cov_sl lt (sc a⁻¹ x).mat
    (by rw [Q.det,N_sc,ha]; field_simp)
  have eq : g = ProjGenLinGroup.mk A := u.unique ⟨A,hA,rfl⟩
  rwa [eq]

theorem two_nonsquares {x y : F p} (u : ¬IsSquare x) (v : ¬IsSquare y) : IsSquare (x*y) := by
  by_contra bad
  have e := quadraticChar_neg_one_iff_not_isSquare.mpr bad
  rw [map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr u,
    quadraticChar_neg_one_iff_not_isSquare.mpr v] at e
  norm_num at e

variable [Large p] [Mixed p]
theorem two_not_square : ¬IsSquare (2 : F p) :=
  fun h => (isSquare_iff_exists_sq _).mp h |>.elim (fun a ha => nonsquare_two a ha.symm)

theorem eight_not_square : ¬IsSquare (8 : F p) := by
  intro h
  obtain ⟨a,ha⟩ := (isSquare_iff_exists_sq _).mp h
  apply nonsquare_two (a / 2)
  have := two (p:=p)
  field_simp
  linear_combination -ha

theorem top_of_char (h : H p ≤ C) (d : p ∣ Nat.card C) : C = ⊤ := by
  have lt := small_index h d
  apply top_unique
  intro g _
  obtain ⟨a,r⟩ := rep_all g
  by_cases s : IsSquare a.N
  · exact cov_square lt r s
  have u : ¬IsSquare (red p (root 4)).N := by
    rw [red_N,show (root 4).N = 8 by decide]
    simpa using eight_not_square (p:=p)
  have v := cov_square lt (r.mul (rep_el 4)) (by rw [N_prod];exact two_nonsquares s u)
  simpa only [mul_inv_cancel_right] using C.mul_mem v (C.inv_mem (h (show el p 4 ∈ H p from ⟨_,rfl⟩)))

end Klein.Family

