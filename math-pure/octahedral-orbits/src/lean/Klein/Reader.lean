import Klein.Family

/-! Worked arithmetic, a streaming residue step and boundary controls. -/
namespace Klein.Reader
open Family

theorem stream (n bit : ℕ) :
    (2 * (n % 840) + bit) % 840 = (2 * n + bit) % 840 := by omega

theorem first : Realized 173 3 := least_exception.1

theorem remainder : 173 % 8 = 5 ∧ 173 % 12 = 5 ∧ 173 % 5 = 3 ∧ 173 % 7 = 5 := by
  decide

theorem changed : Realized 11 4 :=
  (octahedral_exists 11 (by decide) (by decide) (by decide)).2.mpr (by decide +kernel)

theorem root_three : (5 : ZMod 11) ^ 2 = 3 := by decide +kernel

theorem composite : 187 ∈ classes ∧ ¬ Nat.Prime 187 := by decide +kernel

theorem next : Realized 283 3 :=
  (octahedral_exists 283 (by decide +kernel) (by decide) (by decide)).1.mpr (by decide +kernel)

theorem another : Realized 13 4 :=
  (octahedral_exists 13 (by decide) (by decide) (by decide)).2.mpr (by decide +kernel)

theorem sign_matters : IsSquare (7 : ZMod 283) ∧ ¬ IsSquare (-7 : ZMod 283) := by
  constructor
  · exact ⟨63, by decide +kernel⟩
  · let : Fact (Nat.Prime 283) := ⟨by decide +kernel⟩
    let : Large 283 := ⟨by decide⟩
    exact (residue_minus_seven (p:=283)).mpr (by decide)


set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

theorem isolated :
    Realized 19 4 ∧ Realized 43 4 ∧ (4:ZMod 13)^2 = 3 ∧
    (9:ZMod 19)^2 = 5 ∧ (6:ZMod 43)^2 = -7 :=
  ⟨(octahedral_exists 19 (by decide) (by decide) (by decide)).2.mpr (by decide +kernel),
   (octahedral_exists 43 (by decide) (by decide) (by decide)).2.mpr (by decide +kernel),
   by decide +kernel⟩

theorem powers :
    ((3:ℕ)^86 % 173, (5:ℕ)^86 % 173, (166:ℕ)^86 % 173) = (172,172,172) ∧
    (3^6 % 13,5^6 % 13,6^6 % 13) = (1,12,12) ∧
    (3^9 % 19,5^9 % 19,12^9 % 19) = (18,1,18) ∧
    (3^21 % 43,5^21 % 43,36^21 % 43) = (42,42,1) := by decide +kernel

theorem two_records :
    D (root 10) (root 11) 4 2 2 2 = 80 ∧
    D (root 10) (root 3) 4 0 2 0 = 64 ∧
    (4:ℕ)^2 % 13 = 3 ∧ (63:ℕ)^2 % 283 = 7 := by decide +kernel

def onLine (x : Q ℤ) : Bool :=
  (List.finRange 24).any fun i => (minorList x (root i)).all fun m => m % 13 == 0

def testAt (x g : Q ℤ) : Bool := onLine ((x.cj.prod g).prod x)

def flags (g : Q ℤ) : List Bool :=
  [testAt ⟨1,1,5,0⟩ ((root 1).cj.prod g), testAt ⟨1,1,0,5⟩ g,
   testAt ⟨1,4,0,0⟩ g, onLine g]

theorem masks :
    ([root 0,root 1,root 4,⟨0,0,-3,-5⟩].map flags) =
    [[false,true,true,true],[true,false,true,true],
     [true,true,false,true],[true,true,true,false]] := by decide +kernel

def survivors (n : ℕ) : List I :=
  (List.finRange 24).filter fun i => ((flags (root i)).reverse.take n).all id

theorem filters :
    (survivors 1).length = 24 ∧ survivors 2 = [0,1,12,21] ∧
    survivors 3 = [0] ∧ survivors 4 = [] := by decide +kernel

end Klein.Reader

/-! The explicit map is equivariant for the identity on the acting group. -/
namespace Klein.Conjugates
open MulAction

theorem coset_map {G : Type*} [Group G] {H : Subgroup G}
    (norm : Subgroup.normalizer (H : Set G) = H) :
    ∃ e : (G ⧸ H) ≃ Conjugates H,
      (∀ g : G, (e (g : G ⧸ H)).val = conjugate g H) ∧
      ∀ (g : G) (x : G ⧸ H), e (g • x) = g • e x := by
  have map (K : Subgroup G) (h : K = stabilizer G (origin H)) :
      ∃ e : (G ⧸ K) ≃ Conjugates H,
        (∀ g : G, (e (g : G ⧸ K)).val = conjugate g H) ∧
        ∀ (g : G) (x : G ⧸ K), e (g • x) = g • e x := by
    subst K
    have onto : Function.Surjective (ofQuotientStabilizer G (origin H)) := by
      rintro ⟨J,g,hg⟩
      exact ⟨(g : G ⧸ stabilizer G (origin H)), Subtype.ext hg⟩
    exact ⟨Equiv.ofBijective _ ⟨injective_ofQuotientStabilizer G (origin H), onto⟩,
      fun _ => rfl, ofQuotientStabilizer_smul G (origin H)⟩
  exact map H ((stabilizer_origin H).trans norm).symm

end Klein.Conjugates

/-! Keep the six specialized lifts, both ordered tuples and all four
deletion witnesses in the type. The proof follows config_circuit. -/
namespace Klein.Family
open Q
variable {d : ℤ} {p : ℕ} [Fact p.Prime] [Large p] (φ : Z d →+* F p)

theorem explicit_config (q : Config d) (h : valid q) :
    ∃ a b c t u v : G p,
      Rep a (ev φ q.a) ∧ Rep b (ev φ q.b) ∧ Rep c (ev φ q.c) ∧
      Rep t (ev φ q.t) ∧ Rep u (ev φ q.u) ∧ Rep v (ev φ q.v) ∧
      ∃ w : Circuit (G p) (X p) 4,
        w.x = ![v • base p,u • base p,t • base p,base p] ∧
        w.y = ![a • v • base p,u • base p,t • base p,base p] ∧
        w.g = ![1,a,b,c] := by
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
  refine ⟨a,b,c,t,u,v,ra,rb,rc,rt,ru,rv,⟨![v • o,u • o,t • o,o],![a • v • o,u • o,t • o,o],![1,a,b,c],?_,?_⟩,rfl,rfl,rfl⟩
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
