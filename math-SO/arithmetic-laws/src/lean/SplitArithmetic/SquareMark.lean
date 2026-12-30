import SplitArithmetic.SquareOrder

/-! The square mark has no primitive vector. A stationary column gives
twice its first two coordinates, and all such pairs occur. -/
namespace SplitArithmetic.Compass
open Matrix

abbrev P := fork rule
abbrev q := weights value

theorem children (x : Col (Fin 6)) :
    P *ᵥ x = ![x 0+x 5,x 1+x 4,x 2+x 5,x 3+x 4,x 0+x 2,x 1+x 3] := by
  funext i
  change ∑ j,P i j * x j = _
  fin_cases i <;> simp [Fin.sum_univ_succ,P,fork,rule,piece_at]

theorem labels (x : Col (Fin 6)) :
    q x = (x 0-x 2,x 1-x 3) := by
  change (∑ i,x i • value i) = _
  ext <;> simp [Fin.sum_univ_succ,value,right,up,west,sub_eq_add_neg]

def lx : Col (Fin 6) := ![1,0,-1,0,0,0]
def ly : Col (Fin 6) := ![0,1,0,-1,0,0]

theorem exact_mark (v : Plane) : mark P q v ↔ 2 ∣ v.1 ∧ 2 ∣ v.2 := by
  constructor
  · rintro ⟨x,e,rfl⟩
    rw [labels]
    rw [children] at e
    have a : x 0+x 5=x 0 := congrFun e 0
    have b : x 1+x 4=x 1 := congrFun e 1
    have c : x 0+x 2=x 4 := congrFun e 4
    have d : x 1+x 3=x 5 := congrFun e 5
    dsimp; omega
  intro g
  obtain ⟨x,a⟩ := g.1
  obtain ⟨y,b⟩ := g.2
  refine ⟨x • lx + y • ly,?_,?_⟩
  · rw [mulVec_add,mulVec_smul,mulVec_smul,children,children]
    rfl
  rw [labels]
  ext <;> simp [lx,ly] <;> linarith

theorem strict_add {S T : Op} (a : Strict P q (act S)) (b : Strict P q (act T)) :
    Strict P q (act ⟨S.a+T.a,S.b+T.b,S.c+T.c,S.d+T.d⟩) := by
  obtain ⟨M,_,e,v⟩ := extends_signed sheet chart a
  obtain ⟨N,_,g,w⟩ := extends_signed sheet chart b
  have y : (M+N)*P = P*(M+N) := by rw [add_mul,mul_add,e,g]
  obtain ⟨K,u,k,l⟩ := repair sheet q.toAddMonoidHom chart.respects y
  refine ⟨K,positive_legal u,commutes_at_once.mpr k,fun z _ => (l z).trans ?_⟩
  change q _ = _
  rw [add_mulVec,map_add,v,w]
  ext <;> simp [act] <;> ring

theorem even_actions (x y : ℤ) : Strict P q (act ⟨0,0,2*x,2*y⟩) := by
  obtain ⟨u,e,v⟩ := (exact_mark (0,2*x)).mpr ⟨dvd_zero _,dvd_mul_right _ _⟩
  obtain ⟨w,g,h⟩ := (exact_mark (0,2*y)).mpr ⟨dvd_zero _,dvd_mul_right _ _⟩
  obtain ⟨M,t,f,k⟩ := repair sheet q.toAddMonoidHom chart.respects (commuting_map chart 0 e g)
  refine ⟨M,positive_legal t,commutes_at_once.mpr f,fun z _ => (k z).trans ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact marked_map (q:=q) ⟨0,0,2*x,2*y⟩ 0 u w (by simp [v]) (by simp [h]) z

end SplitArithmetic.Compass
