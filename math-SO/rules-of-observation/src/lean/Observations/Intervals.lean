import Observations.Patterns

/-! Finite construction from a central interval of bits and up to
two outside values. The price has no charge for Boolean length. -/
namespace Observations.Examples

variable {m c k t : Nat} {R : Int → Prop}

theorem ordinary_price (hm : 2 ≤ m) (hc : m ≤ c) (p : Fee m c k t) : Feasible m c k t := by
  obtain ⟨s,v,g,l,d⟩ := p
  have a := slots_mono (by omega : 0 < m-1) (by omega : m-1 ≤ m+1)
  exact ⟨(m-1) :: s,valid_cons.mpr ⟨⟨by omega,by omega⟩,v⟩,by rw [List.sum_cons]; omega,
    by rw [cost_cons]; omega,by rw [space_cons]; omega⟩

theorem central (hm : 2 ≤ m) (hc : m ≤ c) (p : Feasible m c k t)
    (R : Int → Prop) (a : Int) (d : Nat) :
    Expresses m c k t (fun e => a ≤ e ∧ e < a+d ∧ R e) := by
  have := (cost_limit p (by omega)).1
  have l : 0 < k := by omega
  induction d with
  | zero =>
    exact uniform_test l (fun x y => ⟨fun _ => by omega,fun _ => by omega⟩)
  | succ d ih =>
    have u := express_when l (buy_point hm hc p (a+d)) (R (a+d))
    apply express_change (express_join ih u)
    intro e
    constructor
    · rintro (h|⟨h,rfl⟩)
      · exact ⟨h.1,by omega,h.2.2⟩
      exact ⟨by omega,by omega,h⟩
    rintro ⟨h,z,w⟩
    by_cases b : e < a+d
    · exact .inl ⟨h,b,w⟩
    · have r : e = a+d := by omega
      exact .inr ⟨r ▸ w,r⟩

theorem inside_cut (hm : 2 ≤ m) (hc : m ≤ c) (p : Feasible m c k t)
    (R : Int → Prop) {n : Int} (hn : 0 < n) :
    Expresses m c k t (fun e => ¬Far n e ∧ R e) := by
  apply express_change (central hm hc p R (1-n) (2*n-1).toNat)
  intro e
  unfold Far
  exact ⟨fun h => ⟨by omega,h.2.2⟩,fun h => ⟨by omega,by omega,h.2⟩⟩

theorem buy_flat (hm : 2 ≤ m) (hc : m ≤ c) (p : Feasible m c k t) (h : OneBit R) :
    Expresses m c k t R := by
  obtain ⟨n,hn,g⟩ := h
  by_cases u : R n
  · apply express_change (express_neg (inside_cut hm hc p (fun e => ¬R e) hn))
    intro a
    by_cases z : Far n a
    · exact ⟨fun _ => (g n a (.inl (Int.le_refl _)) z).mp u,fun v h => h.2 v⟩
    exact ⟨fun h => Classical.byContradiction fun v => h ⟨z,v⟩,fun v h => h.2 v⟩
  apply express_change (inside_cut hm hc p R hn)
  intro a
  exact ⟨And.right,fun v => ⟨fun z => u ((g a n z (.inl (Int.le_refl _))).mp v),v⟩⟩

theorem buy_both (hm : 2 ≤ m) (hc : m ≤ c) (p : Fee m c k t) (h : TwoBits R) :
    Expresses m c k t R := by
  obtain ⟨n,hn,g⟩ := h
  have f := ordinary_price hm hc p
  have := (cost_limit f (by omega)).1
  have l : 0 < k := by omega
  have i := inside_cut hm hc f R hn
  have j := express_when l (buy_threshold hm hc p n) (R n)
  have b := express_when l (express_neg (buy_threshold hm hc p (1-n))) (R (-n))
  apply express_change (express_join i (express_join j b))
  intro a
  constructor
  · rintro (z|⟨u,v⟩|⟨u,v⟩)
    · exact z.2
    · exact (g n a (.inr (.inl (by omega)))).mp u
    exact (g (-n) a (.inr (.inr (by omega)))).mp u
  intro v
  by_cases z : Far n a
  · rcases z with s|s
    · exact .inr (.inl ⟨(g a n (.inr (.inl (by omega)))).mp v,s⟩)
    exact .inr (.inr ⟨(g a (-n) (.inr (.inr (by omega)))).mp v,by omega⟩)
  exact .inl ⟨z,v⟩

theorem three_regions (hm : 2 ≤ m) (hc : m ≤ c) (l : 0 < k) (R : Int → Prop) :
    Expresses m c k t R ↔
    (¬Feasible m c k t → Uniform R) ∧ (¬Fee m c k t → OneBit R) ∧ TwoBits R := by
  refine ⟨fun a => ⟨no_cut (by omega) a,one_bit (by omega) a,two_bits hc (by omega) a⟩,?_⟩
  rintro ⟨u,v,w⟩
  by_cases b : Fee m c k t
  · exact buy_both hm hc b w
  by_cases a : Feasible m c k t
  · exact buy_flat hm hc a (v b)
  exact uniform_test l (u a)

theorem sign_price (hm : 2 ≤ m) (hc : m ≤ c) :
    Expresses m c k t (fun e => 0 < e) ↔ Fee m c k t := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro g
    obtain ⟨n,hn,b⟩ := one_bit (by omega) h g
    have := (b n (-n) (.inl (by omega)) (.inr (by omega))).mp hn
    omega
  intro p
  exact express_change (buy_threshold hm hc p 1) (fun _ => by omega)

theorem sign_onset (hm : 2 ≤ m) :
    Expresses m m k t (fun e => 0 < e) ↔ m+5 ≤ k ∧ 4*(m+2) ≤ 2^t :=
  (sign_price hm (Nat.le_refl _)).trans (first_fee hm)

end Observations.Examples
