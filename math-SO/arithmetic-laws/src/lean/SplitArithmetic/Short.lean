import SplitArithmetic.Residues

/-! A short public bound. A decision answer is one bit. A reconstruction
program must report the whole normalized pair on the same run model. -/
namespace SplitArithmetic.Cost

def tag (m : ℤ) (T : Op) : Key := (T.b.natAbs, T.d % (m*|T.b|))

variable {D : Data} {H : ℕ} {T U : Op} {p : ℕ} {r : ℤ}

theorem same_pair (t : admits D T) (u : admits D U) :
    tag D.m T = tag D.m U ↔ conjugate D.m T U := by
  rw [compressed_classification (nodiv t) (nodiv u),and_iff_right (common t u)]
  simp only [tag,Prod.mk.injEq,sameTag]
  constructor
  · rintro ⟨a,b⟩
    have k : |T.b| = |U.b| := by rw [← Int.natCast_natAbs,a,Int.natCast_natAbs]
    rw [← k] at b
    have h : D.m * |T.b| ∣ U.d-T.d := Int.modEq_iff_dvd.mp b
    refine ⟨k,?_⟩
    rcases abs_choice T.b with c|c
    · rwa [c] at h
    · rwa [c,mul_neg,neg_dvd] at h
  rintro ⟨a,b⟩
  refine ⟨?_,?_⟩
  · rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at a
    exact_mod_cast a
  rw [← a]
  apply Int.modEq_iff_dvd.mpr
  rcases abs_choice T.b with c|c
  · rwa [c]
  · rwa [c,mul_neg,neg_dvd]

theorem unit_pair (v : admits D T) (g : reachAll T up) : tag D.m T = (1,D.s) := by
  have h := (at_unit _).mp g
  unfold tag
  rw [h,mul_one]
  rw [← Int.natCast_natAbs] at h
  rw [show T.b.natAbs = 1 by omega]
  have k : D.s % D.m = T.d % D.m := Int.modEq_iff_dvd.mpr v.2.2
  rw [← k,Int.emod_eq_of_lt D.start D.stop]

theorem yes_pair (s : H ≤ 3) (t : promise D H T) (q : (p,r) ∈ pool D H)
    (y : shifted D.m T r p) : tag D.m T = (p,r) := by
  obtain ⟨prime,limit,a,b,_⟩ := listed.mp q
  have l := prime.one_lt
  have k := tag_limit (nodiv t.1) y
  obtain ⟨dv,rem⟩ := (shift_arithmetic _ _ _ _).mp y
  have e : |T.b| = (p:ℤ) := by
    have h := t.2
    rw [← Int.natCast_natAbs] at k ⊢
    have d := Int.dvd_natAbs.mpr dv
    have f : p = 2 ∨ p = 3 := by omega
    rcases f with rfl|rfl <;> norm_num at d <;> omega
  have i : r % (D.m*p) = T.d % (D.m*p) := Int.modEq_iff_dvd.mpr rem
  unfold tag
  rw [e,← i,Int.emod_eq_of_lt a b]
  rw [← Int.natCast_natAbs] at e
  rw [show T.b.natAbs = p by omega]

theorem short_classification (s : H ≤ 3) (t : promise D H T) (u : promise D H U) :
    (∀ z ∈ pool D H, shifted D.m T z.2 z.1 ↔ shifted D.m U z.2 z.1) ↔
    conjugate D.m T U := by
  constructor
  · intro a
    apply (same_pair t.1 u.1).mp
    by_cases g : reachAll T up
    · have h : reachAll U up := (prime_decision u).mpr fun z j x =>
        (prime_decision t).mp g z j ((a z j).mpr x)
      rw [unit_pair t.1 g,unit_pair u.1 h]
    obtain ⟨⟨p,r⟩,j,y⟩ := find_prime t g
    exact (yes_pair s t j y).trans (yes_pair s u j ((a _ j).mp y)).symm
  rintro c ⟨p,r⟩ j
  have l := (listed.mp j).1.one_lt
  exact (invariant c).2 r (p:ℤ) (by omega)

noncomputable def transcript (m : ℤ) (T : Op) (L : List Ask) :=
  L.map fun q => (q, reply m T q)

def read_pair (D : Data) : List (Ask × ℤ) → Key
  | [] => (1,D.s)
  | (.measure _ _,_) :: l => read_pair D l
  | (.test r p _,a) :: l => if a = 1 then (p.toNat,r) else read_pair D l

theorem read_keys (s : H ≤ 3) (t : promise D H T) (L : List Key)
    (valid : ∀ z ∈ L, z ∈ pool D H)
    (sufficient : reachAll T up ∨ ∃ z ∈ L, shifted D.m T z.2 z.1) :
    read_pair D (transcript D.m T (L.map question)) = tag D.m T := by
  induction L with
  | nil =>
    simp only [List.not_mem_nil,false_and,exists_const,or_false] at sufficient
    exact (unit_pair t.1 sufficient).symm
  | cons z L ih =>
    obtain ⟨p,r⟩ := z
    have a := valid (p,r) (List.mem_cons_self ..)
    have l := (listed.mp a).1.one_lt
    have b : max 1 (p:ℤ) = p := max_eq_right (by omega)
    have h : reply D.m T (question (p,r)) = 1 ↔ shifted D.m T r p := by
      simp [reply,question,b]
    rw [List.map_cons,transcript,List.map_cons]
    change read_pair D ((question (p,r),reply D.m T (question (p,r))) ::
        transcript D.m T (L.map question)) = _
    have k : read_pair D ((question (p,r),reply D.m T (question (p,r))) ::
        transcript D.m T (L.map question)) =
        if reply D.m T (question (p,r)) = 1 then (p,r)
        else read_pair D (transcript D.m T (L.map question)) := by
      simp only [question,read_pair,b,Int.toNat_natCast]
    rw [k]
    split
    · next y => exact (yes_pair s t a (h.mp y)).symm
    · next n =>
      apply ih (fun z g => valid z (List.mem_cons_of_mem _ g))
      rcases sufficient with u|⟨v,hv,y⟩
      · exact .inl u
      rcases List.mem_cons.mp hv with e|e
      · subst v; exact (n (h.mpr y)).elim
      exact .inr ⟨v,e,y⟩

/-- The question strategy uses its ordinary stop bit as a stop signal.
    The label returned at a leaf can use the entire transcript. -/
def recovers (D : Data) (H : ℕ) (P : Program) (out : List (Ask × ℤ) → Key) (B : ℕ) :=
  ∀ T, promise D H T → ∃ L b, Run D.m T P [] L b ∧
    out (transcript D.m T L) = tag D.m T ∧ paid L ≤ B

theorem short_upper (D : Data) (s : H ≤ 3) :
    recovers D H (fixed (questions D H)) (read_pair D) (pool D H).card := by
  intro T u
  obtain ⟨b,g,_⟩ := list_decides u
  refine ⟨_,b,g,read_keys s u _ ?_ ?_,(price_questions _ _).le⟩
  · exact fun _ t => Finset.mem_toList.mp t
  by_cases h : reachAll T up
  · exact .inl h
  obtain ⟨z,f,y⟩ := find_prime u h
  exact .inr ⟨z,Finset.mem_toList.mpr f,y⟩

theorem recovery_lower {P : Program} {out : List (Ask × ℤ) → Key} {B : ℕ}
    (h : 1 ≤ H) (c : recovers D H P out B) : (pool D H).card ≤ B := by
  have a : promise D H (base D) := ⟨(starting D).1,by simpa [base,candidate] using h⟩
  obtain ⟨L,b,j,r,paid_base⟩ := c _ a
  have f : pool D H ⊆ tested D.m L := by
    rintro ⟨p,r'⟩ t
    by_contra n
    have same : ∀ q ∈ L, reply D.m (base D) q = reply D.m (candidate D p r') q := by
      intro q u
      by_contra diff
      exact n (List.mem_toFinset.mpr (List.mem_filterMap.mpr
        ⟨q,u,unique_reply a.1 (starting D).2 t q diff⟩))
    have equal : transcript D.m (base D) L = transcript D.m (candidate D p r') L := by
      apply List.map_congr_left
      exact fun q u => congrArg (fun x => (q,x)) (same q u)
    obtain ⟨K,_,other,z,_⟩ := c _ (alternative t).1
    obtain ⟨rfl,_⟩ := unique (imitate j same) other
    rw [← equal, r] at z
    have w := congrArg Prod.fst z
    simp [tag,base,candidate] at w
    exact (listed.mp t).1.ne_one w.symm
  exact ((Finset.card_le_card f).trans (test_cost _ _)).trans paid_base

theorem short_price (D : Data) (h : 1 ≤ H) (s : H ≤ 3) :
    IsLeast {B : ℕ | ∃ P out, recovers D H P out B} (pool D H).card := by
  refine ⟨⟨_,_,short_upper D s⟩,?_⟩
  rintro B ⟨P,out,c⟩
  exact recovery_lower h c

def example_three : Data := ⟨3,0,9,0,by decide,by decide,by decide,by decide,by decide⟩

theorem four_questions :
    roots example_three = {0} ∧
    pool example_three 3 = {(2,3),(3,0),(3,3),(3,6)} ∧
    (pool example_three 3).card = 4 ∧ SplitArithmetic.budget 3 3 = 18 ∧
    IsLeast {B : ℕ | ∃ P out, recovers example_three 3 P out B} 4 ∧
    IsLeast {B : ℕ | ∃ P, charged example_three 3 P B} 4 := by
  have a : (pool example_three 3).card = 4 := by decide
  refine ⟨by decide,by decide,a,by decide,?_,?_⟩
  · rw [← a]; exact short_price _ (by decide) (by decide)
  · rw [← a]; exact optimum _ (by decide)

def example_four : Data := ⟨1,0,4,0,by decide,by decide,by decide,by decide,by decide⟩

theorem next_bound :
    let A := candidate example_four 2 0
    let B := candidate example_four 4 0
    promise example_four 4 A ∧ promise example_four 4 B ∧
    (∀ z ∈ pool example_four 4, shifted 1 A z.2 z.1 ↔ shifted 1 B z.2 z.1) ∧
    ¬conjugate 1 A B := by
  intro A B
  have a : promise example_four 4 A := ⟨candidate_valid (by decide) (by decide) (by decide),by decide⟩
  have b : promise example_four 4 B := ⟨candidate_valid (by decide) (by decide) (by decide),by decide⟩
  refine ⟨a,b,?_,?_⟩
  · have e : pool example_four 4 = {(2,0)} := by decide
    rw [e]
    intro z y
    obtain rfl := Finset.mem_singleton.mp y
    rw [shift_arithmetic,shift_arithmetic]
    decide
  · exact mt (same_pair a.1 b.1).mpr (by decide)

end SplitArithmetic.Cost
