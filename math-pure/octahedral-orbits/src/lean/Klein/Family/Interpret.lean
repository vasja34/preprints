import Klein.Family.Faces
import Klein.Family.Reduction

namespace Klein.Family
open Q
set_option maxHeartbeats 1200000
variable {p : ℕ} [Fact p.Prime] [Large p]

theorem maybe_of_eq {x y : ℤ} (e : (x : F p) = (y : F p)) : maybeEq x y = true := by
  have bad : ¬smooth (x-y) = true :=
    fun h => smooth_ne (p:=p) h (by rw [Int.cast_sub,e,sub_self])
  simp [maybeEq,Bool.eq_false_iff.mpr bad]

structure Record (x y z : V p) (l m n d e f : ℤ) : Prop where
  nz : x.N * y.N * z.N ≠ 0
  lx : x.N = l
  my : y.N = m
  nz' : z.N = n
  xy : x.dot y = d
  xz : x.dot z = e
  yz : y.dot z = f

namespace Record
variable {x y z : V p} {l m n d e f : ℤ} (h : Record x y z l m n d e f)
include h

theorem maybe {a : ℤ} (s : minor x y z = (a : F p)) :
    maybeEq (tri l m n d e f) (a*(l*m*n)) = true := by
  rw [minor,div_eq_iff h.nz,h.lx,h.my,h.nz',h.xy,h.xz,h.yz] at s
  apply maybe_of_eq (p:=p)
  simpa [tri] using s

theorem maybe_six (s : minor x y z = 6) : maybeSix l m n d e f = true :=
  h.maybe (a:=6) (by simpa using s)

theorem admiss (w : FaceOK x y z) : admissible l m n d e f = true := by
  simp only [admissible,Bool.or_eq_true,Bool.and_eq_true]
  rcases w.2.2.2.1 with a|a|a|a
  · exact .inl (.inl (.inl (h.maybe (a:=2) (by simpa using a))))
  · exact .inl (.inl (.inr (h.maybe (a:=4) (by simpa using a))))
  · refine .inr ⟨h.maybe_six a,?_⟩
    have no : ¬(l = m ∧ l = n) := by
      rintro ⟨rfl,rfl⟩
      exact w.2.2.2.2 a (h.lx.trans h.my.symm) (h.lx.trans h.nz'.symm)
    simp only [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    simpa only [Ne,Bool.and_eq_true,beq_iff_eq] using no
  · exact .inl (.inr (h.maybe (a:=8) (by simpa using a)))
end Record

theorem consequence [Mixed p] {g : G p} {a b : Q ℤ} {c : V p} {n t u v : ℤ}
    (nr : ¬SquareCase p) (r : Rep g c) (hn : std n) (cn : c.N = n)
    (ft : E.dot c = t) (fu : (red p a).dot c = u) (fv : (red p b).dot c = v)
    (ok : cert a b n t u v = true) : g ∈ H p := by
  have e := discriminant (red p a) (red p b) c
  rw [cn,ft,fu,fv,cast_D] at e
  simp only [cert,no_excluded nr e,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨eq,nz⟩,pos⟩,neg⟩ := ok
  let w := candidate (D a b n t u v)
  have e' : (vol (red p a) (red p b) c)^2 = (w : F p)^2 := by
    rw [← e,sq,←Int.cast_mul,eq]
  have recov := recovers (red p a) (red p b) c
  rw [ft,fu,fv,cast_plane] at recov
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e' with s|s
  · apply small_mem nz r hn cn _ pos
    rw [s,cast_recover] at recov
    rw [Int.cast_mul,Int.cast_ofNat]
    exact recov.symm
  · apply small_mem nz r hn cn _ neg
    rw [s,←Int.cast_neg,cast_recover] at recov
    rw [Int.cast_mul,Int.cast_ofNat]
    exact recov.symm

theorem checked [Mixed p] {i j : I} {g : G p} {c : V p} {n : ℤ}
    (nr : ¬SquareCase p) (q : Quad 1 (el p i) (el p j) g)
    (r : Rep g c) (hn : std n) (cn : c.N = (n : F p))
    (guard : minor E (red p (root i)) (red p (root j)) = 6 →
      minor E (red p (root i)) c = 6 ∧ minor E (red p (root j)) c = 6 ∧
      minor (red p (root i)) (red p (root j)) c = 6) :
    g ∈ H p := by
  have a := q.swap_last.geometry rep_E (rep_el i) r
  have b := q.move_b.geometry rep_E (rep_el j) r
  have d := q.move_a.geometry (rep_el i) (rep_el j) r
  have ne := rep_E (p:=p) |>.ne
  have ni := root_ne (p:=p) i
  have nj := root_ne (p:=p) j
  have en : (E : V p).N = ((4:ℤ) : F p) := by simp
  obtain ⟨k,hk⟩ := possible_dot (m:=4) (Or.inl rfl) hn en cn a.2.1
  obtain ⟨l,hl⟩ := possible_dot (root_norm i) hn (red_N _) cn a.2.2.1
  obtain ⟨m,hm⟩ := possible_dot (root_norm j) hn (red_N _) cn b.2.2.1
  have edgeE (v : Q ℤ) : E.dot (red p v) = (E.dot v : ℤ) := by
    simpa only [red_E] using red_dot (p:=p) E v
  let t := values 4 n k
  let u := values (root i).N n l
  let v := values (root j).N n m
  have f : Record E (red p (root i)) c 4 (root i).N n (E.dot (root i)) t u :=
    ⟨mul_ne_zero (mul_ne_zero ne ni) r.ne,en,red_N _,cn,edgeE _,hk,hl⟩
  have g' : Record E (red p (root j)) c 4 (root j).N n (E.dot (root j)) t v :=
    ⟨mul_ne_zero (mul_ne_zero ne nj) r.ne,en,red_N _,cn,edgeE _,hk,hm⟩
  have o : Record (red p (root i)) (red p (root j)) c (root i).N (root j).N n
      ((root i).dot (root j)) u v :=
    ⟨mul_ne_zero (mul_ne_zero ni nj) r.ne,red_N _,red_N _,cn,red_dot _ _,hl,hm⟩
  have ct : eligible (root i) (root j) n t u v = true := by
    simp only [eligible,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true']
    refine ⟨⟨⟨f.admiss a,g'.admiss b⟩,o.admiss d⟩,?_⟩
    by_cases s : special 4 (root i).N (root j).N (E.dot (root i)) (E.dot (root j))
        ((root i).dot (root j)) = true
    · have it : intMinor E (root i) (root j) 6 := by
        simpa only [special,beq_iff_eq,intMinor,N_E] using s
      have cv := cast_minor (p:=p) (by rw [red_E]; exact ne) ni nj it
      obtain ⟨x,y,z⟩ := guard (by simpa using cv)
      exact .inr ⟨⟨f.maybe_six x,g'.maybe_six y⟩,o.maybe_six z⟩
    · exact .inl (Bool.eq_false_iff.mpr s)
  have hv := all_iff.mp (all_iff.mp table i) j
  simp only [q.pair,decide_true,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hv
  have e : verify (root i) (root j) n = true := by
    rcases hn with e|e
    · rw [e]; exact hv.1
    · rw [e]; exact hv.2
  have ch : (!eligible (root i) (root j) n t u v || cert (root i) (root j) n t u v) = true :=
    all_iff.mp (all_iff.mp (all_iff.mp e k) l) m
  rw [ct] at ch
  exact consequence nr r hn cn hk hl hm (by simpa using ch)
end Klein.Family
