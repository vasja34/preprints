import Klein.Family.Matrix

namespace Klein.Family
open Matrix
open scoped MatrixGroups
open Q
variable {p : ℕ} [Fact p.Prime]
noncomputable section

/-- A representative is always nonsingular. -/
def Rep (g : G p) (x : V p) := ∃ b : L p, b.val = x.mat ∧ ProjGenLinGroup.mk b = g

variable {a b : V p} {g h : G p}

theorem gl_mat (A : L p) : A.val.det ≠ 0 :=
  (GeneralLinearGroup.val_det_apply A) ▸ (GeneralLinearGroup.det A).ne_zero

theorem Rep.ne (r : Rep g a) : a.N ≠ 0 := by
  obtain ⟨B,hb,_⟩ := r
  rw [← a.det,← hb]
  exact gl_mat B

theorem rep_all [Large p] (g : G p) : ∃ x, Rep g x := by
  obtain ⟨B,rfl⟩ := ProjGenLinGroup.mk_surjective g
  exact ⟨Q.vec B.val,B,(Q.mat_vec _).symm,rfl⟩

def project (a : V p) (ha : a.N ≠ 0) : G p :=
  ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero a.mat (by rwa [Q.det]))

theorem rep_project (a : V p) (ha : a.N ≠ 0) : Rep (project a ha) a :=
  ⟨GeneralLinearGroup.mkOfDetNeZero a.mat (by rwa [Q.det]),rfl,rfl⟩

theorem Rep.unique (r : Rep g a) (s : Rep h a) : g = h := by
  obtain ⟨A,ha,rfl⟩ := r
  obtain ⟨B,hb,rfl⟩ := s
  rw [show A = B from Units.ext (ha.trans hb.symm)]

theorem Rep.mul (r : Rep g a) (s : Rep h b) : Rep (g*h) (a.prod b) := by
  obtain ⟨A,ha,rfl⟩ := r
  obtain ⟨B,hb,rfl⟩ := s
  exact ⟨A*B,by rw [Units.val_mul,ha,hb,Q.mat_prod],map_mul _ _ _⟩

theorem scalar_mul (B : L p) (t : (F p)ˣ) :
    (B * GeneralLinearGroup.scalar _ t).val = t.val • B.val := by
  rw [Units.val_mul,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,
    ← Matrix.smul_one_eq_diagonal,Matrix.mul_smul,mul_one]

theorem Rep.scale (r : Rep g a) {t : F p} (nt : t ≠ 0) : Rep g (sc t a) := by
  obtain ⟨A,ha,rfl⟩ := r
  let u : (F p)ˣ := Units.mk0 t nt
  exact ⟨A * GeneralLinearGroup.scalar _ u,by rw [scalar_mul,ha,Q.mat_sc]; rfl,
    by rw [map_mul,ProjGenLinGroup.mk_scalar,mul_one]⟩

theorem Rep.rescale [Large p] (r : Rep g a) (s : Rep g b) : ∃ t : F p, t ≠ 0 ∧ b = sc t a := by
  obtain ⟨A,ha,rfl⟩ := r
  obtain ⟨B,hb,eq⟩ := s
  obtain ⟨u,rfl⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp eq.symm
  exact ⟨u.val,u.ne_zero,Q.mat_inj (by rw [← hb,scalar_mul,ha,Q.mat_sc])⟩

theorem Rep.unscale {s : F p} (r : Rep g (sc s a)) (hs : s ≠ 0) : Rep g a := by
  simpa only [sc_mul,inv_mul_cancel₀ hs,sc_one] using r.scale (inv_ne_zero hs)

theorem rep_one : Rep (1 : G p) e := ⟨1,Q.mat_e.symm,rfl⟩
theorem rep_E [Large p] : Rep (1 : G p) E := by
  have h := rep_one.scale (two (p:=p))
  rw [show sc (2:F p) e = E by ext <;> simp [sc,e,E]] at h
  exact h

theorem Rep.inv (r : Rep g a) : Rep g⁻¹ a.cj := by
  have h : a.cj.N ≠ 0 := by simpa [Q.N,Q.dot,Q.cj] using r.ne
  have u := (rep_project a.cj h).mul r
  rw [Q.cj_prod] at u
  have eq := u.unique (rep_one.scale r.ne)
  rw [show g⁻¹ = project a.cj h from (eq_inv_of_mul_eq_one_left eq).symm]
  exact rep_project a.cj h

theorem Rep.change {u v : G p} {x y : V p} (r : Rep g a) (s : Rep u x) (t : Rep v y) :
    Rep (u * g * v) ((x.prod a).prod y) := (s.mul r).mul t

end
end Klein.Family
