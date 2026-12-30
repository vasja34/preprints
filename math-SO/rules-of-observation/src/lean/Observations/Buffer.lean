import Observations.Descendants

/-! Interpreting the positive and negative uses of a split as real
words gives a stabilizing remainder, supported on descendants. -/
namespace Observations.Tables
variable {α : Type} [DecidableEq α] {T : Book α} {v x : α} {d : Nat} {w : α → Int}

theorem one_coefficient (h : Down T v x) (n : Int) :
    ∃ s t, Eqw (Decl T) s t ∧ Spanned T v s ∧ Spanned T v t ∧
      ∀ i, number s i - number t i = row T i x * n := by
  have a (k : Nat) :
      ∃ s t, Eqw (Decl T) s t ∧ Spanned T v s ∧ Spanned T v t ∧
        ∀ i, number s i - number t i = row T i x * (k:Int) := by
    refine ⟨copies [x] k,copies (T.children x) k,copies_preserve (.rule rfl) _,
      span_copies (by simpa [Spanned] using h) _,span_copies (fun _ e => child h e) _,?_⟩
    intro i
    rw [number_repeat,number_repeat,number_one,row,Int.mul_comm (unitAt x i - _),Int.mul_sub]
  by_cases p : 0 ≤ n
  · simpa only [Int.toNat_of_nonneg p] using a n.toNat
  obtain ⟨s,t,e,b,c,g⟩ := a (-n).toNat
  refine ⟨t,s,e.back,c,b,fun i => ?_⟩
  have f := g i
  rw [Int.toNat_of_nonneg (by omega),Int.mul_neg] at f
  omega

theorem coefficients (l : ∀ x, ¬Down T v x → w x = 0) (xs : List α) :
    ∃ s t, Eqw (Decl T) s t ∧ Spanned T v s ∧ Spanned T v t ∧
      ∀ i, number s i - number t i = dot xs (row T i) w := by
  induction xs with
  | nil => exact ⟨[],[],same _,by simp [Spanned],by simp [Spanned],fun _ => rfl⟩
  | cons a xs ih =>
    obtain ⟨s,t,e,b,c,g⟩ := ih
    by_cases h : Down T v a
    · obtain ⟨u,r,f,m,n,j⟩ := one_coefficient h (w a)
      refine ⟨_,_,both f e,span_append m b,span_append n c,?_⟩
      intro i
      have q := g i
      have p := j i
      rw [number_add,number_add,dot,total_cons]
      unfold dot at q; omega
    exact ⟨s,t,e,b,c,fun i => by rw [dot,total_cons,l a h,Int.mul_zero,Int.zero_add,g i]; rfl⟩

theorem buffer (h : Kills T d) (hd : 0 < d) (v : α) :
    ∃ t, Spanned T v t ∧ Eqw (Decl T) (copies [v] d ++ t) t := by
  obtain ⟨w,g⟩ := h v
  obtain ⟨s,t,e,_,l,b⟩ := coefficients (localized h hd g) T.nodes
  refine ⟨t,l,Eqw.chain (.order (List.perm_iff_count.mpr ?_)) e⟩
  intro i
  have f := b i
  rw [g] at f
  have u : number (copies [v] d ++ t) i = number s i := by
    rw [number_add,number_repeat,number_one]; omega
  unfold number at u; omega

omit [DecidableEq α] in
theorem absorb {s : List α} (p : Covered (Decl T) [v] s)
    (l : Eqw (Decl T) (copies [v] d ++ s) s) :
    Eqw (Decl T) (copies [v] 1) (copies [v] (1+d)) := by
  obtain ⟨r,e⟩ := p
  rw [copies_add,copies_one]
  have u := l.extra r
  rw [List.append_assoc] at u
  exact e.chain (u.back.chain ((in_front _ e.back).chain (swap _ _)))

end Observations.Tables
