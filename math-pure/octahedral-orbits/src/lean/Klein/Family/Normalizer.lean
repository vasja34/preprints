import Klein.Family.Faces

/-! The three projective axes and their normalizer. -/
namespace Klein.Family
open Q
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
variable {p : ℕ} [Fact p.Prime] [Large p]

def qi : V p := ⟨0,1,0,0⟩
def qj : V p := ⟨0,0,1,0⟩
def qk : V p := ⟨0,0,0,1⟩

theorem ri : Rep (el p 1) qi := by
  have h := rep_el (p:=p) 1
  rw [show root 1 = ⟨0,2,0,0⟩ by decide,
    show red p ⟨0,2,0,0⟩ = sc 2 qi by ext <;> simp [red,sc,qi]] at h
  exact h.unscale two

theorem rj : Rep (el p 2) qj := by
  have h := rep_el (p:=p) 2
  rw [show root 2 = ⟨0,0,2,0⟩ by decide,
    show red p ⟨0,0,2,0⟩ = sc 2 qj by ext <;> simp [red,sc,qj]] at h
  exact h.unscale two

theorem rk : Rep (el p 3) qk := by
  have h := rep_el (p:=p) 3
  rw [show root 3 = ⟨0,0,0,2⟩ by decide,
    show red p ⟨0,0,0,2⟩ = sc 2 qk by ext <;> simp [red,sc,qk]] at h
  exact h.unscale two

theorem sign_of_commute {a b : V p} {x y : G p} (r : Rep x a) (s : Rep y b)
    (m : x*y = y*x) : a.prod b = b.prod a ∨ a.prod b = sc (-1) (b.prod a) := by
  have h := r.mul s
  rw [m] at h
  obtain ⟨t,_,eq⟩ := (s.mul r).rescale h
  have val := congrArg Q.N eq
  rw [N_sc,N_prod,N_prod,mul_comm a.N b.N] at val
  have st : t^2 = 1^2 := mul_right_cancel₀ (mul_ne_zero s.ne r.ne)
    (by rw [val.symm,one_pow,one_mul])
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp st with ht|ht
  · exact Or.inl (by rwa [ht,sc_one] at eq)
  · exact Or.inr (ht ▸ eq)

theorem neg_eq_imp {x : F p} (h : x = -x) : x = 0 :=
  (mul_eq_zero.mp (show 2*x=0 by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h)).resolve_left two

omit [Large p] in
theorem Rep.prop {g h : G p} {x y : V p} (u : Rep g x) (v : Rep h y)
    (t : F p) (e : x = sc t y) : g = h := by
  have ne : t ≠ 0 := by
    intro z
    have a := u.ne
    rw [e,N_sc,z] at a
    simp at a
  exact u.unique (e.symm ▸ v.scale ne)

theorem central (g : G p) (hi : el p 1 * g = g * el p 1) (hj : el p 2 * g = g * el p 2) :
    g = 1 ∨ g = el p 1 ∨ g = el p 2 ∨ g = el p 3 := by
  obtain ⟨q,r⟩ := rep_all g
  have i := sign_of_commute ri r hi
  have j := sign_of_commute rj r hj
  simp only [qi,qj,prod,sc,zero_mul,mul_zero,zero_add,add_zero,zero_sub,sub_zero,one_mul,mul_one,
    neg_mul,neg_neg,Q.mk.injEq] at i j
  rcases i with i|i <;> rcases j with j|j
  · have h₁ : q.i = 0 := neg_eq_imp (by tauto)
    have h₂ : q.j = 0 := neg_eq_imp (by tauto)
    have h₃ : q.k = 0 := neg_eq_imp (by tauto)
    exact Or.inl (r.prop rep_one q.r (by ext <;> simp [sc,e,h₁,h₂,h₃]))
  · have h₁ : q.r = 0 := neg_eq_imp (by tauto)
    have h₂ : q.j = 0 := neg_eq_imp (by tauto)
    have h₃ : q.k = 0 := neg_eq_imp (by tauto)
    exact Or.inr (Or.inl (r.prop ri q.i (by ext <;> simp [sc,qi,h₁,h₂,h₃])))
  · have h₁ : q.i = 0 := neg_eq_imp (by tauto)
    have h₂ : q.r = 0 := neg_eq_imp (by tauto)
    have h₃ : q.k = 0 := neg_eq_imp (by tauto)
    exact Or.inr (Or.inr (Or.inl (r.prop rj q.j (by ext <;> simp [sc,qj,h₁,h₂,h₃]))))
  · have h₁ : q.i = 0 := neg_eq_imp (by tauto)
    have h₂ : q.j = 0 := neg_eq_imp (by tauto)
    have h₃ : q.r = 0 := neg_eq_imp (by tauto)
    exact Or.inr (Or.inr (Or.inr (r.prop rk q.k (by ext <;> simp [sc,qk,h₁,h₂,h₃]))))

def Axis (i : I) := i = 1 ∨ i = 2 ∨ i = 3
instance (i : I) : Decidable (Axis i) := by unfold Axis; infer_instance

def act (u i : I) := times (times u i) (invI u)
theorem act_ok (u i : I) : MulAut.conj (el p u) (el p i) = el p (act u i) := by
  rw [MulAut.conj_apply,inv_ok,times_ok,times_ok,act]

theorem act_axis (u i : I) (h : Axis i) : Axis (act u i) := by
  have t : allI (fun u => allI (fun i => decide (Axis i → Axis (act u i)))) = true := by
    decide +kernel
  exact of_decide_eq_true (all_iff.mp (all_iff.mp t u) i) h

theorem move_axes (i j : I) (hi : Axis i) (hj : Axis j) (hne : i ≠ j) :
    ∃ u, act u 1 = i ∧ act u 2 = j := by
  have t : allI (fun i => allI (fun j => decide (Axis i → Axis j → i ≠ j →
    (List.finRange 24).any (fun u => decide (act u 1 = i ∧ act u 2 = j)) = true))) = true := by
    decide +kernel
  obtain ⟨u,_,e⟩ := List.any_eq_true.mp (of_decide_eq_true
    (all_iff.mp (all_iff.mp t i) j) hi hj hne)
  exact ⟨u,of_decide_eq_true e⟩

theorem axes_normalizer (g : G p)
    (hi : ∃ i, Axis i ∧ MulAut.conj g (el p 1) = el p i)
    (hj : ∃ j, Axis j ∧ MulAut.conj g (el p 2) = el p j) : g ∈ H p := by
  obtain ⟨i,ai,ei⟩ := hi
  obtain ⟨j,aj,ej⟩ := hj
  have ne : i ≠ j := fun h => (show (1:I) ≠ 2 by decide)
    (el_inj ((MulAut.conj g).injective (by rw [ei,ej,h])))
  obtain ⟨u,ui,uj⟩ := move_axes i j ai aj ne
  have co (k : I) (ek : MulAut.conj g (el p k) = el p (act u k)) :
      el p k * ((el p u)⁻¹ * g) = (el p u)⁻¹ * g * el p k := by
    rw [← act_ok,MulAut.conj_apply,MulAut.conj_apply] at ek
    have q := congrArg (fun a => (el p u)⁻¹ * a * g) ek.symm
    simpa [mul_assoc] using q
  have t := central _ (co 1 (by rw [ui,ei])) (co 2 (by rw [uj,ej]))
  have m : (el p u)⁻¹ * g ∈ H p := by
    rcases t with h|h|h|h <;> rw [h]
    · exact (H p).one_mem
    all_goals exact ⟨_,rfl⟩
  simpa only [mul_inv_cancel_left] using (H p).mul_mem (show el p u ∈ H p from ⟨_,rfl⟩) m


theorem axis_info {i : I} (a : Axis i) : (root i).N = 4 ∧ i ≠ 0 ∧ times i i = 0 := by
  rcases a with rfl|rfl|rfl <;> decide +kernel

theorem axis_square {i : I} (a : Axis i) : el p i * el p i = 1 := by
  rw [times_ok,(axis_info a).2.2,el_zero]

theorem axis_nontrivial {i : I} (a : Axis i) : el p i ≠ 1 := by
  intro e
  exact (axis_info a).2.1 (el_inj (e.trans el_zero.symm))

theorem Axis.of_info {i : I} (n : (root i).N = 4) (ne : i ≠ 0) (s : times i i = 0) :
    Axis i := by
  have t : allI (fun i => decide ((root i).N = 4 → i ≠ 0 → times i i = 0 → Axis i)) =
      true := by decide +kernel
  exact of_decide_eq_true (all_iff.mp t i) n ne s

omit [Large p] in
theorem norm_conj {a b : V p} {g h : G p} (r : Rep g a) (s : Rep h b) :
    ∃ c, Rep (MulAut.conj g h) c ∧ c.N = b.N := by
  refine ⟨_,((r.mul s).mul r.inv).scale (inv_ne_zero r.ne),?_⟩
  rw [N_sc,N_prod,N_prod,N_cj]
  have := r.ne
  field_simp

variable [Mixed p]

theorem image_axis (g : G p) {i : I} (a : Axis i) (m : MulAut.conj g (el p i) ∈ H p) :
    ∃ j, Axis j ∧ MulAut.conj g (el p i) = el p j := by
  obtain ⟨j,ej⟩ := m
  refine ⟨j,Axis.of_info ?_ ?_ ?_,ej.symm⟩
  · obtain ⟨q,r⟩ := rep_all g
    obtain ⟨c,s,h⟩ := norm_conj r (rep_el i)
    rw [← ej] at s
    obtain ⟨t,_,e⟩ := s.rescale (rep_el j)
    rcases root_norm j with n|n
    · exact n
    have y := congrArg Q.N e
    rw [N_sc,h,red_N,red_N,n,(axis_info a).1] at y
    norm_num at y
    apply False.elim
    apply nonsquare_two t
    exact mul_right_cancel₀ four (by linear_combination -y)
  · rintro rfl
    exact axis_nontrivial a (p:=p) ((MulAut.conj g).injective
      (by rw [← ej,el_zero,map_one]))
  · apply el_inj (p:=p)
    rw [← times_ok,ej,← map_mul,axis_square a,map_one,el_zero]

theorem rigid (g : G p) (u : MulAut.conj g (el p 1) ∈ H p)
    (v : MulAut.conj g (el p 2) ∈ H p) : g ∈ H p :=
  axes_normalizer g (image_axis _ (by decide) u) (image_axis _ (by decide) v)

theorem self_normalizing : Subgroup.normalizer (H p : Set (G p)) = H p := by
  refine le_antisymm ?_ Subgroup.le_normalizer
  intro g h
  have t (i : I) : MulAut.conj g (el p i) ∈ H p :=
    (Subgroup.mem_normalizer_iff.mp h _).mp (show el p i ∈ H p from ⟨_,rfl⟩)
  exact rigid g (t 1) (t 2)

theorem unique_axes (x : X p) (u : el p 1 • x = x) (v : el p 2 • x = x) : x = base p := by
  obtain ⟨a,rfl⟩ := MulAction.exists_smul_eq (G p) (base p) x
  apply (fix_base a).mpr
  apply (H p).inv_mem_iff.mp
  apply rigid <;> rw [MulAut.conj_apply,inv_inv,mem_base] <;> assumption

end Klein.Family

