import Klein.Family.Quadratic
import Klein.Circuit

/-! Four deletion witnesses, certified over three quadratic rings. -/
namespace Klein.Family
open Q
variable {d : ℤ}

structure Config (d : ℤ) where
  a : W d
  b : W d
  c : W d
  t : W d
  u : W d
  v : W d

def atPoint (x a : W d) := (x.cj.prod a).prod x

def obstruction (q : Config d) (i : I) :=
  zout (atPoint q.t (zroot d i)) ||
  zout (atPoint q.u (zroot d i)) ||
  zout (atPoint q.v (q.a.cj.prod (zroot d i)))

def valid (q : Config d) : Prop :=
  smooth q.a.N.norm = true ∧ smooth q.b.N.norm = true ∧ smooth q.c.N.norm = true ∧
  smooth q.t.N.norm = true ∧ smooth q.u.N.norm = true ∧ smooth q.v.N.norm = true ∧
  zin q.a = true ∧ zin q.b = true ∧
  zin (atPoint q.t q.a) = true ∧ zin (atPoint q.t q.c) = true ∧
  zin (atPoint q.u q.b) = true ∧ zin (atPoint q.u q.c) = true ∧
  zin (atPoint q.v (q.a.cj.prod q.b)) = true ∧ zin (atPoint q.v (q.a.cj.prod q.c)) = true ∧
  allI (obstruction q) = true

instance (q : Config d) : Decidable (valid q) := by unfold valid; infer_instance

variable {p : ℕ} [Fact p.Prime] [Large p] (φ : Z d →+* F p)

omit [Large p] in
theorem rep_at {x a : W d} {r g : G p} (hx : Rep r (ev φ x)) (ha : Rep g (ev φ a)) :
    Rep (r⁻¹*g*r) (ev φ (atPoint x a)) := by
  simpa only [atPoint,ev_cj,ev_prod] using (hx.inv.mul ha).mul hx

theorem fix_at {x a : W d} {r g : G p} (hx : Rep r (ev φ x)) (ha : Rep g (ev φ a))
    (ok : zin (atPoint x a) = true) : g • r • base p = r • base p :=
  (mem_base _ _).mp (zin_mem φ (rep_at φ hx ha) ok)

theorem agree_at {x a b : W d} {r g h : G p}
    (hx : Rep r (ev φ x)) (ha : Rep g (ev φ a)) (hb : Rep h (ev φ b))
    (ok : zin (atPoint x (a.cj.prod b)) = true) : g • r • base p = h • r • base p := by
  apply (diff_fix _ _ _).mp
  apply fix_at φ hx _ ok
  simpa only [ev_cj,ev_prod] using ha.inv.mul hb

include φ in
theorem config_circuit (q : Config d) (h : valid q) : Nonempty (Circuit (G p) (X p) 4) := by
  obtain ⟨na,nb,nc,nt,nu,nv,oa,ob,ta,tc,ub,uc,vb,vc,allBad⟩ := h
  obtain ⟨a,ra⟩ := rep_exists φ q.a na
  obtain ⟨b,rb⟩ := rep_exists φ q.b nb
  obtain ⟨c,rc⟩ := rep_exists φ q.c nc
  obtain ⟨t,rt⟩ := rep_exists φ q.t nt
  obtain ⟨u,ru⟩ := rep_exists φ q.u nu
  obtain ⟨v,rv⟩ := rep_exists φ q.v nv
  have a0 := (fix_base _).mpr (zin_mem φ ra oa)
  have b0 := (fix_base _).mpr (zin_mem φ rb ob)
  have at' := fix_at φ rt ra ta
  have ct := fix_at φ rt rc tc
  have bu := fix_at φ ru rb ub
  have cu := fix_at φ ru rc uc
  have bv := (agree_at φ rv ra rb vb).symm
  have cv := (agree_at φ rv ra rc vc).symm
  let o := base p
  refine ⟨⟨![v • o,u • o,t • o,o],![a • v • o,u • o,t • o,o],![1,a,b,c],?_,?_⟩⟩
  · intro i j ne
    fin_cases i <;> fin_cases j <;> first | exact False.elim (ne rfl) | exact one_smul (G p) _ | rfl | exact a0 | exact b0 | exact at' | exact ct | exact bu | exact cu | exact bv | exact cv
  · rintro ⟨g,ext⟩
    have h0 : g • o = o := ext 3
    obtain ⟨i,rfl⟩ := (show ∃ i, el p i = g from (fix_base _).mp h0)
    have z := all_iff.mp allBad i
    simp only [obstruction,Bool.or_eq_true] at z
    rcases z with (f|f)|f
    · exact zout_not φ (rep_at φ rt (rep_zroot φ i)) f ((mem_base _ _).mpr (ext 2))
    · exact zout_not φ (rep_at φ ru (rep_zroot φ i)) f ((mem_base _ _).mpr (ext 1))
    · have r : Rep (a⁻¹ * el p i) (ev φ (q.a.cj.prod (zroot d i))) := by
        simpa only [ev_cj,ev_prod] using ra.inv.mul (rep_zroot φ i)
      exact zout_not φ (rep_at φ rv r) f
        ((mem_base _ _).mpr ((diff_fix _ _ _).mpr (ext 0).symm))

end Klein.Family
