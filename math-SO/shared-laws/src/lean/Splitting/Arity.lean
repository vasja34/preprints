import Splitting.Consequence

namespace Splitting.Logic
open Splitting Splitting.Term Splitting.Marks Splitting.Panels Splitting.Identities

variable {d h z : Term} {p : Matrix 1} {L : List Term}

/-- Add the number of roots an atom could have after its neutral root. -/
def allowance : Matrix 1 → Nat
  | .eqn x y => max (degreeBound x) (degreeBound y) - 1
  | .neg q => allowance q
  | .both q r | .either q r => allowance q + allowance r

def atOne (q : Matrix 1) (z : Term) : Prop := Holds a (fun _ => z) q

def Far (L : List Term) (z : Term) : Prop := ∀ h ∈ L, ¬ z ≃ₛ h

theorem atOne_equiv (q : Matrix 1) (eq : z ≃ₛ h) : atOne q z ↔ atOne q h :=
  holds_congr (X := fun _ => z) (Y := fun _ => h) (fun _ => eq) _ _

theorem neutral_input (q : SheetExpr (Fin 1)) :
    interpret a (fun _ => c) q ≃ₛ c := by
  induction q with
  | var => exact .refl _
  | zero => exact .refl _
  | pair _ _ x y => exact (Eqv.pair x y).trans cc
  | bar _ x => exact mirror_congr x
  | prod _ _ x _ => exact change_code x _

theorem collect_roots (P : Term → Prop) (n : Nat) :
    (∃ L : List Term, L.length = n ∧ Distinct L ∧ ∀ h ∈ L, P h) ∨
    (∃ L : List Term, L.length < n ∧ ∀ z, Far L z → ¬ P z) := by
  classical
  induction n with
  | zero => exact .inl ⟨[],rfl,.nil,by simp⟩
  | succ n ih =>
    rcases ih with ⟨L,len,dis,all⟩ | ⟨L,len,no⟩
    · by_cases new : ∃ z, Far L z ∧ P z
      · obtain ⟨z,fresh,ok⟩ := new
        refine .inl ⟨z::L,congrArg Nat.succ len,.cons fresh dis,?_⟩
        intro h hh
        rcases List.mem_cons.mp hh with rfl | hh
        · exact ok
        · exact all h hh
      · exact .inr ⟨L,by omega,fun z hz h => new ⟨z,hz,h⟩⟩
    · exact .inr ⟨L,by omega,no⟩

def Steady (p : Matrix 1) : Prop :=
  ∃ (L : List Term) (b : Prop), L.length ≤ allowance p ∧
    ∀ z, ¬ z ≃ₛ c → Far L z → (atOne p z ↔ b)

theorem atom_steady (x y : SheetExpr (Fin 1)) : Steady (.eqn x y) := by
  let n := max (degreeBound x) (degreeBound y)
  let eq := atOne (.eqn x y)
  let f := fun z => gap (interpret a (fun _ => z : Fin 1 → Term) x)
                          (interpret a (fun _ => z : Fin 1 → Term) y)
  have lawf (z : Term) : f z ≃ₛ c ↔ eq z := offset_zero _ _
  have deg : DegreeAtMost n f := by
    have H := difference_degree (fun _ : Fin 1 => a) x y
    simp only [act_mark] at H
    exact H
  rcases collect_roots (fun z => ¬ z ≃ₛ c ∧ eq z) n with
    ⟨L,len,dis,roots⟩ | ⟨L,len,none⟩
  · have fresh (u : Term) (hu : u ∈ L) : ¬ c ≃ₛ u :=
      fun eq => (roots u hu).1 eq.symm
    have van : ∀ z, f z ≃ₛ c := by
      refine enough_roots (L := c :: L) deg (.cons fresh dis) ?_ ?_
      · rw [List.length_cons,len]; exact Nat.lt_succ_self n
      intro z hz
      apply (lawf z).mpr
      rcases List.mem_cons.mp hz with rfl|hz
      · exact (neutral_input x).trans (neutral_input y).symm
      exact (roots z hz).2
    exact ⟨[],True,Nat.zero_le _, fun z _ _ => iff_true_intro ((lawf z).mp (van z))⟩
  · refine ⟨L,False,?_,fun z hz away => iff_false_intro (fun h => none z away ⟨hz,h⟩)⟩
    change L.length ≤ n - 1
    omega

theorem matrix_steady (p : Matrix 1) : Steady p := by
  induction p with
  | eqn x y => exact atom_steady x y
  | neg _ ih =>
    obtain ⟨L,b,size,ok⟩ := ih
    exact ⟨L,¬ b,size,fun z hz out => not_congr (ok z hz out)⟩
  | both _ _ lh rh =>
    obtain ⟨L,b,ls,l⟩ := lh
    obtain ⟨R,g,rs,r⟩ := rh
    refine ⟨L++R,b ∧ g,?_,fun z hz out => and_congr
      (l z hz (fun t ht => out t (List.mem_append_left R ht)))
      (r z hz (fun t ht => out t (List.mem_append_right L ht)))⟩
    rw [List.length_append]
    exact Nat.add_le_add ls rs
  | either _ _ lh rh =>
    obtain ⟨L,b,ls,l⟩ := lh
    obtain ⟨R,g,rs,r⟩ := rh
    refine ⟨L++R,b ∨ g,?_,fun z hz out => or_congr
      (l z hz (fun t ht => out t (List.mem_append_left R ht)))
      (r z hz (fun t ht => out t (List.mem_append_right L ht)))⟩
    rw [List.length_append]
    exact Nat.add_le_add ls rs

theorem one_spectrum (hd : ¬ d ≃ₛ c) (p : Matrix 1) :
    SomeAt d p ↔ ∃ z, atOne p z ∧ Fits d z := by
  rw [reference_spectrum hd]
  constructor
  · rintro ⟨Y,ok,all⟩
    have h (i : Fin 1) : Y i ≃ₛ Y 0 := by
      rw [Subsingleton.elim i 0]
      exact .refl _
    exact ⟨Y 0,(holds_congr h _ p).mp ok, all 0⟩
  · rintro ⟨z,ok,hit⟩
    exact ⟨fun _ => z,ok,fun _ => hit⟩

theorem far_point (hd : ¬ d ≃ₛ c) (L : List Term) :
    ∃ z, Fits d z ∧ ¬ z ≃ₛ c ∧ Far L z := by
  obtain ⟨i,_,out⟩ := escape hd c (c::L)
  exact ⟨shifted c d i,⟨_,(neutral _).symm⟩,
    fun bad => out c (List.mem_cons_self ..) (.inl bad),
    fun t ht bad => out t (List.mem_cons_of_mem c ht) (.inl bad)⟩

/-- A non-universal spectrum has a bounded finite list of generators. -/
theorem one_dichotomy (p : Matrix 1) :
    (∀ d, ¬ d ≃ₛ c → SomeAt d p) ∨
    (∃ L : List Term, L.length ≤ allowance p ∧
      (∀ h ∈ L, ¬ h ≃ₛ c) ∧
      ∀ d, ¬ d ≃ₛ c → (SomeAt d p ↔ ∃ h ∈ L, Fits d h)) := by
  classical
  by_cases all : ∀ d, ¬ d ≃ₛ c → SomeAt d p
  · exact .inl all
  obtain ⟨L,b,size,ok⟩ := matrix_steady p
  have nc : ¬ atOne p c := fun zero =>
    all (fun d hd => (one_spectrum hd p).mpr ⟨c,zero,c,act_neutral _⟩)
  have nb : ¬ b := by
    intro yes
    apply all
    intro d hd
    obtain ⟨z,hit,hz,away⟩ := far_point hd L
    exact (one_spectrum hd p).mpr ⟨z,(ok z hz away).mpr yes,hit⟩
  let good := fun h => decide (atOne p h)
  have inside (h : Term) : h ∈ L.filter good ↔ h ∈ L ∧ atOne p h := by
    simp only [List.mem_filter,good,decide_eq_true_eq]
  refine .inr ⟨L.filter good,Nat.le_trans (List.length_filter_le _ _) size,?_,?_⟩
  · exact fun h hh eq => nc ((atOne_equiv p eq).mp ((inside h).mp hh).2)
  intro d hd
  rw [one_spectrum hd]
  constructor
  · rintro ⟨z,yes,hit⟩
    have hz : ¬ z ≃ₛ c := fun h => nc ((atOne_equiv p h).mp yes)
    have found : ∃ t ∈ L, z ≃ₛ t := by
      apply Classical.byContradiction
      intro bad
      exact nb ((ok z hz (fun t ht eq => bad ⟨t,ht,eq⟩)).mp yes)
    obtain ⟨t,ht,eq⟩ := found
    exact ⟨t,(inside t).mpr ⟨ht,(atOne_equiv p eq).mp yes⟩,
      (fits_congr (.refl d) eq).mp hit⟩
  · rintro ⟨t,ht,hit⟩
    exact ⟨t,((inside t).mp ht).2,hit⟩

def multiplications : SheetExpr (Fin 1) → Nat
  | .var _ | .zero => 0
  | .pair p q => multiplications p + multiplications q
  | .bar p => multiplications p
  | .prod p q => multiplications p + multiplications q + 1

def price : Matrix 1 → Nat
  | .eqn x y => multiplications x + multiplications y
  | .neg q => price q
  | .both q r | .either q r => price q + price r

theorem degree_price (e : SheetExpr (Fin 1)) :
    degreeBound e ≤ multiplications e + 1 := by
  induction e <;> simp only [multiplications,degreeBound] <;> omega

theorem allowance_price (q : Matrix 1) : allowance q ≤ price q := by
  induction q with
  | eqn x y =>
    have := degree_price x
    have := degree_price y
    simp only [allowance,price]
    omega
  | neg _ h => exact h
  | both _ _ h g | either _ _ h g => exact Nat.add_le_add h g

theorem no_product_code (h : Term) :
    multiplications (actionExpr (V := Fin 1) (.var 0) h) = 0 := by
  induction h <;> simp_all [actionExpr,multiplications]

theorem list_price (L : List Term) : price (listMatrix L) = L.length := by
  induction L with
  | nil => rfl
  | cons h L ih =>
    simp only [listMatrix,price,scalarMatrix,multiplications,no_product_code,ih,List.length_cons]
    omega

theorem double_misses (z : Term) (hz : ¬ z ≃ₛ c) : ¬ Fits (z ◇ z) z := by
  rintro ⟨v,hit⟩
  have eq : act z (v ◇ v) ≃ₛ act z a := by
    rw [act_mark]
    exact (join_data z v v).trans hit
  have k := (faithful _ hz _ _).mp eq
  have bad : act (a ◇ a) v ≃ₛ a := k
  rcases (build_mark _ _).mp bad with ⟨u,_⟩ | ⟨u,_⟩
  · exact distinct_letters.2.1 u.symm
  · cases (normal_iff _ _).mp u

theorem no_finite_cover (L : List Term) (nz : ∀ h ∈ L, ¬ h ≃ₛ c) :
    ∃ d : Term, ¬ d ≃ₛ c ∧ ∀ h ∈ L, ¬ Fits d h := by
  induction L with
  | nil => exact ⟨a, distinct_letters.2.2, by simp⟩
  | cons z L ih =>
    obtain ⟨d,hd,miss⟩ := ih (fun h mem => nz h (List.mem_cons_of_mem _ mem))
    have hz := nz z (List.mem_cons_self ..)
    have twice : ¬ z ◇ z ≃ₛ c :=
      fun bad => hz ((double_cancel z c).mp (bad.trans cc.symm))
    have hit : Fits (z ◇ z) (act d (z ◇ z)) := ⟨d,interchange _ _⟩
    refine ⟨act d (z ◇ z),fun eq => twice (((no_zero _ _).mp eq).resolve_left hd),?_⟩
    intro h mem k
    rcases List.mem_cons.mp mem with rfl|mem
    · exact double_misses h hz (fits_trans hit k)
    exact miss h mem (fits_trans ⟨_,.refl _⟩ k)

/-- Distinct maxima are incomparable even after forgetting direction. -/
def Maxima (L : List Term) : Prop :=
  L.Nodup ∧ ∀ x ∈ L, ∀ y ∈ L, Fits x y → x = y

theorem inject_below {L R : List Term} (nd : L.Nodup)
    (cover : ∀ x ∈ L, ∃ y ∈ R, Fits x y)
    (sep : ∀ x ∈ L, ∀ z ∈ L, ∀ y ∈ R, Fits x y → Fits z y → x = z) :
    L.length ≤ R.length := by
  classical
  induction L generalizing R with
  | nil => exact Nat.zero_le _
  | cons x L ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    have tail := fun {z : Term} (mem : z ∈ L) => List.mem_cons_of_mem x mem
    obtain ⟨y,my,xy⟩ := cover x (List.mem_cons_self ..)
    have shortened : L.length ≤ (R.erase y).length := by
      refine ih nd ?_ ?_
      · intro z mz
        obtain ⟨t,mt,zt⟩ := cover z (tail mz)
        have ne : t ≠ y := by
          intro h
          subst t
          have e := sep x (List.mem_cons_self ..) z (tail mz) y my xy zt
          exact out (e.symm ▸ mz)
        exact ⟨t,(List.mem_erase_of_ne ne).mpr mt,zt⟩
      · exact fun u mu v mv w mw => sep u (tail mu) v (tail mv) w (List.mem_of_mem_erase mw)
    rw [List.length_erase_of_mem my] at shortened
    have pos : 0 < R.length := List.length_pos_of_mem my
    rw [List.length_cons]
    omega

/-- An observer may already know a whole class of admissible coefficients.
    Restricting to a class closed under taking nonzero multiples leaves
    the same lower bound for maxima belonging to that class. -/
theorem relative_price {S : Term → Prop} (up : Upper S) (hs : Live S)
    (inh : ∃ d, S d) (L : List Term) (inside : ∀ h ∈ L, S h) (mx : Maxima L)
    (p : Matrix 1) (same : ∀ d, S d → (SomeAt d p ↔ ∃ z ∈ L, Fits d z)) :
    L.length ≤ price p := by
  rcases one_dichotomy p with all | ⟨R,small,live,rep⟩
  · obtain ⟨d,hd,bad⟩ := no_finite_cover L (fun h mem => hs _ (inside h mem))
    obtain ⟨e,he⟩ := inh
    have hn := act_nonzero (hs e he) hd
    have hi := up e he (act e d) hn ⟨d,.refl _⟩
    obtain ⟨t,mem,h⟩ := (same _ hi).mp (all _ hn)
    exact False.elim (bad t mem (fits_trans ⟨e,interchange _ _⟩ h))
  · apply Nat.le_trans _ (Nat.le_trans small (allowance_price p))
    apply inject_below mx.1
    · intro x hx
      have mem := inside x hx
      exact (rep x (hs _ mem)).mp ((same x mem).mpr ⟨x,hx,fits_refl x⟩)
    intro x hx z hz y hy xy zy
    have yin := up x (inside x hx) y (live y hy) xy
    obtain ⟨t,ht,yt⟩ := (same y yin).mp ((rep y (live y hy)).mpr ⟨y,hy,fits_refl y⟩)
    exact (mx.2 x hx t ht (fits_trans xy yt)).trans (mx.2 z hz t ht (fits_trans zy yt)).symm

theorem price_lower (L : List Term) (nz : ∀ h ∈ L, ¬ h ≃ₛ c) (mx : Maxima L)
    (p : Matrix 1) (same : ∀ d, ¬ d ≃ₛ c → (SomeAt d p ↔ ∃ z ∈ L, Fits d z)) :
    L.length ≤ price p := by
  exact relative_price (S := fun d => ¬ d ≃ₛ c) (fun _ _ _ nonzero _ => nonzero)
    (fun _ live => live) ⟨a,distinct_letters.2.2⟩ L nz mx p same

theorem optimal_price (L : List Term) (nz : ∀ h ∈ L, ¬ h ≃ₛ c) (mx : Maxima L) :
    price (listMatrix L) = L.length ∧
    (∀ d, SomeAt d (listMatrix L) ↔ ∃ h ∈ L, Fits d h) ∧
    ∀ p : Matrix 1, (∀ d, ¬ d ≃ₛ c → (SomeAt d p ↔ SomeAt d (listMatrix L))) →
        price (listMatrix L) ≤ price p := by
  refine ⟨list_price L,fun d => list_test d L nz,?_⟩
  intro p same
  rw [list_price]
  exact price_lower L nz mx p (fun d hd => (same d hd).trans (list_test d _ nz))

end Splitting.Logic
