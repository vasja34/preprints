import Observations.Clamping

/-! Match one successful split under a change of coordinates. First
change the total excess, then distribute the prescribed total of pairs. -/
namespace Observations.Examples

variable {a b k j u v p q z t : Int}

theorem excess_step (hk : 0 < k) (ht : Ends (3*k) (a+b) t) :
    ∃ x y, Ends k a x ∧ Ends k b y ∧ x+y=t ∧ crossPairs a b = crossPairs x y := by
  rcases ht with h|h|h
  · exact ⟨a,b,.inl rfl,.inl rfl,h,rfl⟩
  · by_cases l : a < k
    · exact ⟨a,t-a,.inl rfl,.inr (.inl (by omega)),by omega,by unfold crossPairs; omega⟩
    by_cases r : b < k
    · exact ⟨t-b,b,.inr (.inl (by omega)),.inl rfl,by omega,by unfold crossPairs; omega⟩
    exact ⟨k,t-k,.inr (.inl (by omega)),.inr (.inl (by omega)),by omega,
      by unfold crossPairs; omega⟩
  · by_cases l : -k < a
    · exact ⟨a,t-a,.inl rfl,.inr (.inr (by omega)),by omega,by unfold crossPairs; omega⟩
    by_cases r : -k < b
    · exact ⟨t-b,b,.inr (.inr (by omega)),.inl rfl,by omega,by unfold crossPairs; omega⟩
    exact ⟨-k,t+k,.inr (.inr (by omega)),.inr (.inr (by omega)),by omega,
      by unfold crossPairs; omega⟩

theorem redistribute (hk : 0 < k) (hj : 0 < j) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : Cap (k+j) (a+b) t) :
    ∃ x y, 0 ≤ x ∧ 0 ≤ y ∧ Cap k a x ∧ Cap j b y ∧ x+y=t := by
  rcases ht with h|h
  · exact ⟨a,b,ha,hb,.inl rfl,.inl rfl,h⟩
  by_cases l : a < k
  · exact ⟨a,t-a,ha,by omega,.inl rfl,.inr (by omega),by omega⟩
  by_cases r : b < j
  · exact ⟨t-b,b,by omega,hb,.inr (by omega),.inl rfl,by omega⟩
  exact ⟨k,t-k,by omega,by omega,.inr (by omega),.inr (by omega),by omega⟩

theorem fix_cross (hk : 0 < k) (g : Cap k (crossPairs a b) z) :
    ∃ x y, Ends k a x ∧ Ends k b y ∧ x+y=a+b ∧ crossPairs x y = z := by
  rcases g with h|h
  · exact ⟨a,b,.inl rfl,.inl rfl,rfl,h⟩
  unfold crossPairs at h
  by_cases l : 0 ≤ a
  · exact ⟨z+max (a+b) 0,-(z+max (-(a+b)) 0),.inr (.inl (by omega)),
      .inr (.inr (by omega)),by omega,by unfold crossPairs; omega⟩
  exact ⟨-(z+max (-(a+b)) 0),z+max (a+b) 0,.inr (.inr (by omega)),
    .inr (.inl (by omega)),by omega,by unfold crossPairs; omega⟩

theorem rematch (hk : 0 < k) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : Ends (3*k) (a+b) t) (hq : Cap (3*k) (u+v+crossPairs a b) q) :
    ∃ x y i l, Ends k a x ∧ Ends k b y ∧ Cap k u i ∧ Cap k v l ∧ 0 ≤ i ∧ 0 ≤ l ∧
      x+y=t ∧ i+l+crossPairs x y=q := by
  obtain ⟨s,r,as',br,st,g⟩ := excess_step hk ht
  rw [g,show 3*k=k+k+k by omega] at hq
  obtain ⟨w,f,hw,_,aw,bf,eq⟩ := redistribute (by omega : 0 < k+k) hk (by omega : 0 ≤ u+v)
    (cross_pos s r) hq
  obtain ⟨i,l,hi,hl,ui,vl,h⟩ := redistribute hk hk hu hv aw
  obtain ⟨x,y,sx,ry,et,c⟩ := fix_cross hk bf
  exact ⟨x,y,i,l,ends_chain hk as' sx,ends_chain hk br ry,ui,vl,hi,hl,et.trans st,
    by rw [h,c,eq]⟩

end Observations.Examples
