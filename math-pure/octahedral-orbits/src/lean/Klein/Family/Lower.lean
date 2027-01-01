import Klein.Family.Labels
import Klein.Factor
import Klein.Conjugates
/-! One obstruction to binarity for every prime greater than seven. -/
namespace Klein.Family
open Q MulAction
variable {p : ℕ} [Fact p.Prime] [Large p]
noncomputable section

omit [Large p] in
instance finiteG : Finite (G p) :=
  Finite.of_surjective Matrix.ProjGenLinGroup.mk Matrix.ProjGenLinGroup.mk_surjective

def base (p : ℕ) [Fact p.Prime] [Large p] : X p := ((1 : G p) : X p)
def T : Q ℤ := ⟨3,2,1,1⟩
def U : Q ℤ := ⟨2,1,-2,0⟩

theorem rep_from_norm {v : Q ℤ} (h : smooth v.N = true) : (red p v).N ≠ 0 := by
  rw [red_N]
  exact smooth_ne h

def t (p : ℕ) [Fact p.Prime] [Large p] : G p :=
  project (red p T) (rep_from_norm (by decide))
def u (p : ℕ) [Fact p.Prime] [Large p] : G p :=
  project (red p U) (rep_from_norm (by decide))

theorem rt : Rep (t p) (red p T) := rep_project _ _
theorem ru : Rep (u p) (red p U) := rep_project _ _

theorem mem_base (a b : G p) : a⁻¹ * b * a ∈ H p ↔ b • a • base p = a • base p := by
  have h := inside_stab (base p) a b
  rwa [show stabilizer (G p) (base p) = H p from stabilizer_quotient (H p)] at h

theorem fix_base (a : G p) : a • base p = base p ↔ a ∈ H p := by
  simpa using (mem_base 1 a).symm

theorem two_fixed (g : G p) (h : g • base p = base p) (k : g • t p • base p = t p • base p) :
    g = 1 := by
  obtain ⟨i,rfl⟩ := (show ∃ i, el p i = g from (fix_base g).mp h)
  have e : allI (fun i =>
    decide (i ≠ 0 → away ((T.cj.prod (root i)).prod T) = true)) = true := by decide +kernel
  by_cases hi : i = 0
  · subst i
    exact el_zero
  have r := ((rt (p:=p)).inv.mul (rep_el i)).mul rt
  simp only [red_cj,red_prod] at r
  exact False.elim (outside r (of_decide_eq_true (all_iff.mp e i) hi) ((mem_base _ _).mpr k))

theorem faithful : FaithfulSMul (G p) (X p) := by
  constructor
  intro a b h
  exact inv_mul_eq_one.mp (two_fixed (a⁻¹*b)
    ((diff_fix _ _ _).mpr (h _)) ((diff_fix _ _ _).mpr (h _)))

def alt (p : ℕ) [Fact p.Prime] [Large p] : G p := t p * el p 16 * (t p)⁻¹
theorem overlap : (el p 4)⁻¹ * alt p = u p * el p 20 * (u p)⁻¹ := by
  have a := (rep_el (p:=p) 4).inv.mul ((rt.mul (rep_el 16)).mul rt.inv)
  have b := ((ru (p:=p)).mul (rep_el 20)).mul ru.inv
  simp only [red_cj,red_prod] at a b
  exact matched a b (by decide +kernel)

theorem moves : el p 4 • u p • base p ≠ u p • base p := by
  intro h
  have e := ((ru (p:=p)).inv.mul (rep_el 4)).mul ru
  simp only [red_prod,red_cj] at e
  exact outside e (by decide +kernel) ((mem_base _ _).mpr h)

theorem lower : ¬RCLe (G p) (X p) 2 := by
  intro h
  obtain ⟨d,hd⟩ := pair_rule.mp h (el p 4) (alt p)
  have d0 := (hd (base p)).1 (Or.inl ((fix_base _).mpr ⟨4,rfl⟩))
  have d1 : d • t p • base p = t p • base p := by
    apply (hd _).1
    right
    simp only [alt,mul_smul,inv_smul_smul,(fix_base _).mpr (show el p 16 ∈ H p from ⟨16,rfl⟩)]
  have agree : el p 4 • u p • base p = alt p • u p • base p := by
    apply (diff_fix _ _ _).mp
    simp only [overlap,mul_smul,inv_smul_smul,(fix_base _).mpr (show el p 20 ∈ H p from ⟨20,rfl⟩)]
  have m := (hd _).2 agree
  rw [two_fixed d d0 d1,one_smul] at m
  exact moves m.symm

end
end Klein.Family
