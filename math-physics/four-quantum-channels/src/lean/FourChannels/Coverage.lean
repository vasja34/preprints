module

public import FourChannels.Decision

@[expose] public section
noncomputable section

/-! Which address sets suffice? A missing condition permits a sparse, symmetric
direction through the mixed preparation that preserves all observed entries. -/

namespace FourChannels
open Kind Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

section
variable {D : Type} [Fintype D] [DecidableEq D] {Q : Finset (Quad D)} {T U : Table D}

def seen (Q : Finset (Quad D)) (x : Quad D) := x ∈ Q ∨ x.rev ∈ Q

def CoversEntries (Q : Finset (Quad D)) :=
  (∀ a b i j, a ≠ b → seen Q ⟨a,b,i,j⟩) ∧
  (∀ a b i j, a ≠ b → seen Q ⟨a,a,i,j⟩ ∨ seen Q ⟨b,b,i,j⟩)

theorem Observes.seen_entry (e : Observes Q T U) (h : Channel T) (g : Channel U)
    {a b i j : D} (hs : seen Q ⟨a,b,i,j⟩) :
    T ⟨a,b,i,j⟩ = U ⟨a,b,i,j⟩ := by
  rcases hs with hx|hx
  · exact e _ hx
  have r {V : Table D} (p : Channel V) : star (V ⟨b,a,j,i⟩) = V ⟨a,b,i,j⟩ :=
    p.positive.isHermitian.apply (i,a) (j,b)
  rw [← r h,← r g]
  exact congrArg star (e _ hx)

theorem covers_complete (c : CoversEntries Q) (h : Channel T) (g : Channel U)
    (e : Observes Q T U) : T = U := by
  funext x
  obtain ⟨a,b,i,j⟩ := x
  by_cases s : seen Q ⟨a,b,i,j⟩
  · exact e.seen_entry h g s
  obtain rfl : a = b := by_contra fun f => s (c.1 a b i j f)
  have t : ∑ u, T ⟨u,u,i,j⟩ = ∑ u, U ⟨u,u,i,j⟩ := (h.trace i j).trans (g.trace i j).symm
  rw [← sum_erase_add _ _ (mem_univ a),← sum_erase_add _ (fun u => U ⟨u,u,i,j⟩) (mem_univ a)] at t
  have f : ∑ u ∈ univ.erase a, T ⟨u,u,i,j⟩ = ∑ u ∈ univ.erase a, U ⟨u,u,i,j⟩ :=
    sum_congr rfl fun u hu => e.seen_entry h g
      ((c.2 u a i j (mem_erase.mp hu).1).resolve_right s)
  rw [f] at t
  exact add_left_cancel t

structure Sparse (Q : Finset (Quad D)) (v : Quad D → ℝ) : Prop where
  nz : v ≠ 0
  symm : ∀ x, v x.rev = v x
  trace : ∀ i j, ∑ a, v ⟨a,a,i,j⟩ = 0
  hidden : ∀ x ∈ Q, v x = 0
  size : ∃ S : Finset (Quad D), S.card ≤ 4 ∧ ∀ x, v x ≠ 0 → x ∈ S

def mark (x : Quad D) : Quad D → ℝ := fun y => if y = x ∨ y = x.rev then 1 else 0

omit [Fintype D] in
theorem mark_rev (x y : Quad D) : mark x y.rev = mark x y := by
  obtain ⟨a,b,i,j⟩ := x
  obtain ⟨u,v,s,t⟩ := y
  simp only [mark,Quad.rev,Quad.mk.injEq]
  grind

omit [Fintype D] in
theorem mark_hidden {x : Quad D} (hx : ¬seen Q x) {y : Quad D} (hy : y ∈ Q) :
    mark x y = 0 := by
  simp only [mark,ite_eq_right_iff,one_ne_zero]
  unfold seen at hx
  grind

theorem uncovered_off {a b i j : D} (hab : a ≠ b) (h : ¬seen Q ⟨a,b,i,j⟩) :
    Sparse Q (mark ⟨a,b,i,j⟩) := by
  let x : Quad D := ⟨a,b,i,j⟩
  constructor
  · intro e
    have f := congrFun e x
    simp [x,mark] at f
  · exact mark_rev _
  · intro s t
    apply sum_eq_zero
    intro c _
    simp only [mark,Quad.rev,Quad.mk.injEq]
    grind
  · exact fun _ hy => mark_hidden h hy
  · refine ⟨{x,x.rev},?_,?_⟩
    · exact (card_insert_le _ _).trans (by simp)
    · intro y hy
      simp [mark] at hy
      simp only [x,mem_insert,mem_singleton]
      exact or_iff_not_imp_left.mpr hy

theorem uncovered_diag {a b i j : D} (hab : a ≠ b) (h : ¬seen Q ⟨a,a,i,j⟩)
    (f : ¬seen Q ⟨b,b,i,j⟩) :
    Sparse Q (mark ⟨a,a,i,j⟩ - mark ⟨b,b,i,j⟩) := by
  let x : Quad D := ⟨a,a,i,j⟩
  let y : Quad D := ⟨b,b,i,j⟩
  constructor
  · intro e
    have u := congrFun e x
    simp [x,mark,Quad.rev,hab] at u
  · intro u
    simp only [Pi.sub_apply,mark_rev]
  · intro s t
    have aux (z : D) :
        (∑ c, mark ⟨z,z,i,j⟩ ⟨c,c,s,t⟩) = if s = i ∧ t = j ∨ s = j ∧ t = i then (1 : ℝ) else 0 := by
      rw [sum_eq_single z]
      · simp [mark,Quad.rev]
      · intro c _ hn
        simp [mark,Quad.rev,hn]
      · simp
    simp only [Pi.sub_apply,sum_sub_distrib,aux,sub_self]
  · intro u hu
    simp only [Pi.sub_apply,mark_hidden h hu,mark_hidden f hu,sub_self]
  · refine ⟨{x,x.rev,y,y.rev},?_,?_⟩
    · have l := card_insert_le x ({x.rev,y,y.rev} : Finset _)
      have m := card_insert_le x.rev ({y,y.rev} : Finset _)
      have n := card_insert_le y ({y.rev} : Finset _)
      rw [card_singleton] at n
      omega
    · intro u hu
      simp only [Pi.sub_apply,mark] at hu
      simp only [mem_insert,mem_singleton,x,y]
      grind

theorem sparse_direction (h : ¬CoversEntries Q) : ∃ v, Sparse Q v := by
  rw [CoversEntries,not_and_or] at h
  push Not at h
  rcases h with ⟨a,b,i,j,e,k⟩|⟨a,b,i,j,e,k,l⟩
  · exact ⟨_,uncovered_off e k⟩
  · exact ⟨_,uncovered_diag e k l⟩


end
section
variable {D : Type} [Fintype D] [LinearOrder D] [Nonempty D] {Q : Finset (Quad D)} {F : Set (Table D)}

theorem sparse_ambiguity (h : ¬CoversEntries Q) (hf : F.Finite) :
    ∃ T, Channel T ∧ T ∉ F ∧ Observes Q T (standard D mixed) ∧
      ∃ S : Finset (Quad D), S.card ≤ 4 ∧ ∀ x, T x ≠ standard D mixed x → x ∈ S := by
  obtain ⟨v,hv⟩ := sparse_direction h
  let b := (Fintype.card D : ℝ)⁻¹ / (‖choi (fun x => (v x : ℂ))‖ + 1)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨t,ht,hm⟩ := (Set.Ioo_infinite hb).exists_notMem_finite
    (hf.preimage (drift_injective hv.nz).injOn)
  obtain ⟨S,hs,hS⟩ := hv.size
  refine ⟨drift v t,drift_channel hv.symm hv.trace ht,hm,?_,S,hs,?_⟩
  · intro x hx
    simp [drift,hv.hidden x hx]
  · intro x e
    apply hS
    intro hx
    exact e (by simp [drift,hx])

def Determines (Q : Finset (Quad D)) :=
  ∀ T U, Channel T → Channel U → Observes Q T U → T = U

def Distinguishes (Q : Finset (Quad D)) (F : Set (Table D)) :=
  ∀ T U, Channel T → Channel U → Observes Q T U → (T ∈ F ↔ U ∈ F)

def CertifiesMixed (Q : Finset (Quad D)) (F : Set (Table D)) :=
  ∀ T, Channel T → Observes Q T (standard D mixed) → T ∈ F

theorem coverage_iff (hf : F.Finite) (hm : standard D mixed ∈ F) :
    (CoversEntries Q ↔ Determines Q) ∧ (CoversEntries Q ↔ Distinguishes Q F) ∧
    (CoversEntries Q ↔ CertifiesMixed Q F) := by
  have a : CoversEntries Q → Determines Q := fun c _ _ h g e => covers_complete c h g e
  have b : Determines Q → Distinguishes Q F := by
    intro h T U ht hu e
    rw [h T U ht hu e]
  have c : Distinguishes Q F → CertifiesMixed Q F :=
    fun h T ht e => (h T _ ht (standard_channel _) e).mpr hm
  have d : CertifiesMixed Q F → CoversEntries Q := by
    intro h
    by_contra f
    obtain ⟨T,ht,no,e,_⟩ := sparse_ambiguity f hf
    exact no (h T ht e)
  exact ⟨⟨a,d ∘ c ∘ b⟩,⟨b ∘ a,d ∘ c⟩,⟨c ∘ b ∘ a,d⟩⟩

theorem coverage_on_mixed {P : Policy D} (hf : F.Finite) (hm : standard D mixed ∈ F)
    (hp : Solves P F) {q b} (r : Run P (standard D mixed) [] q b) :
    CoversEntries q.toFinset := by
  apply (coverage_iff hf hm).2.2.mpr
  obtain ⟨_,_,s,h⟩ := hp _ (standard_channel mixed)
  have hb : b = true := (r.unique s).2.trans (h.mpr hm)
  intro T ht e
  have u := r.transfer (U := T) fun x hx => e x (List.mem_toFinset.mpr hx)
  obtain ⟨_,_,s',h'⟩ := hp T ht
  exact h'.mp ((s'.unique u).2.trans hb)

open scoped Classical in
def compareList (Q : Finset (Quad D)) (F : Set (Table D)) (ans : List ℂ) : Bool :=
  decide (∃ U ∈ F, ans = Q.toList.map U)

omit [Nonempty D] in
theorem fixed_list (Q : Finset (Quad D)) (h : CoversEntries Q) (hf : ∀ U ∈ F, Channel U) :
    Solves (fixed Q.toList (compareList Q F)) F ∧
    ∀ T q b, Run (fixed Q.toList (compareList Q F)) T [] q b → q.length = Q.card := by
  constructor
  · intro T ht
    refine ⟨_,_,fixed_run _ _ _,?_⟩
    simp only [compareList,decide_eq_true_eq,List.map_eq_map_iff,mem_toList]
    constructor
    · rintro ⟨U,hu,e⟩
      rwa [covers_complete h ht (hf U hu) e]
    · exact fun u => ⟨T,u,fun _ _ => rfl⟩
  · intro T q b r
    rw [(r.unique (fixed_run _ _ _)).1,length_toList]

end
section
variable {A : Type} [Fintype A] [LinearOrder A] [Nonempty A]

omit [Nonempty A] in
theorem address_coverage (z : A) : CoversEntries (addresses z) := by
  constructor
  · intro a b i j e
    simp only [seen,Quad.rev,address_mem]
    grind
  · intro a b i j e
    simp only [seen,Quad.rev,address_mem]
    grind

theorem optimal_list (F : Set (Table A)) (hf : F.Finite) (hm : standard A mixed ∈ F)
    (hc : ∀ U ∈ F, Channel U) (z : A) :
    (∃ P, Solves P F ∧ ∀ T q b, Run P T [] q b →
       2*q.length + Fintype.card A = Fintype.card A ^ 4) ∧
    ∀ S, Solves S F → ∃ xs, Run S (standard A mixed) [] xs true ∧
        Fintype.card A ^ 4 ≤ 2*xs.length + Fintype.card A := by
  obtain ⟨a,b⟩ := fixed_list (addresses z) (address_coverage z) hc
  refine ⟨⟨_,a,fun T q u r => ?_⟩,?_⟩
  · rw [b T q u r,count_addresses]
  · intro S h
    obtain ⟨xs,v,r,hv⟩ := h _ (standard_channel mixed)
    obtain rfl := hv.mpr hm
    exact ⟨xs,r,adaptive_lower hf hm h r⟩
end

end FourChannels
