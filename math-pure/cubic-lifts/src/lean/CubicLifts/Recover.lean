module

public import CubicLifts.Update

/-! The coefficient algorithm. Its inputs are the reduction, the slope,
the two abscissae and the two measured heights. Lower levels are computed
recursively, then each coefficient is extended by one digit. -/

@[expose] public section
namespace CubicLifts
variable {p k : ℕ} [Fact p.Prime]

def truncatePair (c : Level p k × Level p k) :=
  (lower p k c.1,lower p k c.2)

def extendPair (p k : ℕ) [Fact p.Prime] (b : ZMod (p^(k+1)) × ZMod (p^(k+1))) :
    Level p k × Level p k := (b.1.val,b.2.val)

theorem truncate_extend (b : ZMod (p^(k+1)) × ZMod (p^(k+1))) :
    truncatePair (extendPair p k b) = b := by simp [truncatePair,extendPair]

omit [Fact p.Prime] in
theorem disc_truncate (c : Level p k × Level p k) (m t : Level p k) :
    lower p k (lineDisc c m t) = lineDisc (truncatePair c) (lower p k m) (lower p k t) := by
  simp [truncatePair,lineDisc,disc,map_ofNat]

theorem lower_zero (x : Level p 0) : lower p 0 x = ↑(reduce p 0 x).val := by
  have he : (reduce p 0 x).val = x.val % p := by
    have h := congrArg ZMod.val (congrArg (reduce p 0) (ZMod.natCast_zmod_val x))
    rwa [map_natCast,ZMod.val_natCast,eq_comm] at h
  have hh : lower p 0 x = (x.val : ZMod (p^(0+1))) := by rw [← map_natCast (lower p 0),ZMod.natCast_zmod_val]
  rw [hh,he]
  rw [show x.val%p = x.val%(p^(0+1)) by rw [pow_one]]
  exact (ZMod.natCast_mod _ _).symm

theorem lower_reduce (x : Level p (k+1)) :
    reduce p k (lower p (k+1) x) = reduce p (k+1) x := by
  rw [← ZMod.natCast_zmod_val x,map_natCast,map_natCast,map_natCast]

theorem lower_agree {c c' : Level p k × Level p k} (h : truncatePair c = truncatePair c') :
    pairMap (reduce p k) c = pairMap (reduce p k) c' := by
  obtain ⟨v,rfl⟩ := all_updates c' c (congrArg Prod.fst h) (congrArg Prod.snd h)
  simp [pairMap,update,shift]

def readDigit (z : Level p k) : ZMod p := ↑(z.val / p^(k+1))

theorem read_digit {z : Level p k} (h : lower p k z = 0) : z = digit p k (readDigit z) := by
  obtain ⟨i,rfl,_⟩ := residual_digit h
  have hp := pow_pos (Fact.out : Nat.Prime p).pos (k+1)
  have he : (digit p k i).val = p^(k+1)*i.val := by
    rw [digit,stride,← Nat.cast_mul,ZMod.val_natCast_of_lt]
    exact (Nat.mul_lt_mul_of_pos_left i.val_lt hp).trans_eq (pow_succ _ _).symm
  rw [readDigit,he,Nat.mul_div_cancel_left _ hp,ZMod.natCast_zmod_val]

def correction (c : Level p k × Level p k) (m t : Level p k) (x : ZMod p) :=
  -readDigit (lineDisc c m t) / multiplier (reduce p k m) x

def improve (c : Level p k × Level p k) (m t u : Level p k) (x y : ZMod p) :=
  update c (solve x y (correction c m t x) (correction c m u y))

def recover (a : ZMod p × ZMod p) (x y : ZMod p) :
    (k : ℕ) → Level p k → Level p k → Level p k → Level p k × Level p k
  | 0, m,t,u => improve (extendPair p 0 (a.1.val,a.2.val)) m t u x y
  | k+1, m,t,u =>
    let f := lower p (k+1)
    let b := recover a x y k (f m) (f t) (f u)
    improve (extendPair p (k+1) b) m t u x y

theorem improve_correct (hp : 5 ≤ p) {c b : Level p k × Level p k} {m t u : Level p k}
    {P Q : ZMod p × ZMod p} (h : truncatePair c = truncatePair b)
    (ho : ordinary (pairMap (reduce p k) c) (-(reduce p k m),1) P)
    (ho' : ordinary (pairMap (reduce p k) c) (-(reduce p k m),1) Q) (hne : P.1 ≠ Q.1)
    (ht : reduce p k t = phase (-(reduce p k m),1) P)
    (hu : reduce p k u = phase (-(reduce p k m),1) Q)
    (h₁ : lineDisc c m t = 0) (h₂ : lineDisc c m u = 0) : improve b m t u P.1 Q.1 = c := by
  have e (z) (hz : lineDisc c m z = 0) : lower p k (lineDisc b m z) = 0 := by
    rw [disc_truncate,← h,← disc_truncate,hz,map_zero]
  rw [lower_agree h] at ho ho'
  let U : RowData b m := ⟨P,ho,t,ht,_,read_digit (e t h₁)⟩
  let V : RowData b m := ⟨Q,ho',u,hu,_,read_digit (e u h₂)⟩
  exact (U.step_correct V hp hne c (congrArg Prod.fst h) (congrArg Prod.snd h) h₁ h₂).symm

theorem recover_correct (hp : 5 ≤ p) {a P Q : ZMod p × ZMod p}
    {c : Level p k × Level p k} {m t u : Level p k} (hc : pairMap (reduce p k) c = a)
    (ho : ordinary a (-(reduce p k m),1) P) (ho' : ordinary a (-(reduce p k m),1) Q)
    (hne : P.1 ≠ Q.1) (ht : reduce p k t = phase (-(reduce p k m),1) P)
    (hu : reduce p k u = phase (-(reduce p k m),1) Q)
    (h₁ : lineDisc c m t = 0) (h₂ : lineDisc c m u = 0) :
    recover a P.1 Q.1 k m t u = c := by
  induction k with
  | zero =>
    rw [recover]
    apply improve_correct hp _ (hc.symm ▸ ho) (hc.symm ▸ ho') hne ht hu h₁ h₂
    rw [truncate_extend]
    rw [← hc,truncatePair,lower_zero,lower_zero]; rfl
  | succ k ih =>
    have e (z) (hz : lineDisc c m z = 0) :
        lineDisc (truncatePair c) (lower p (k+1) m) (lower p (k+1) z) = 0 := by
      rw [← disc_truncate,hz,map_zero]
    have h := ih (c := truncatePair c) (m := lower p (k+1) m)
      (t := lower p (k+1) t) (u := lower p (k+1) u)
      (by simpa only [truncatePair,pairMap,lower_reduce] using hc)
      (by rw [lower_reduce]; exact ho) (by rw [lower_reduce]; exact ho')
      (by rw [lower_reduce,lower_reduce]; exact ht) (by rw [lower_reduce,lower_reduce]; exact hu)
      (e t h₁) (e u h₂)
    simp only [recover,h]
    exact improve_correct hp (truncate_extend _).symm (hc.symm ▸ ho) (hc.symm ▸ ho') hne ht hu h₁ h₂

end CubicLifts
