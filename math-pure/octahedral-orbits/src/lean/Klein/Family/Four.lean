import Klein.Family.Word
import Klein.Family.Boundary
import Klein.Hudson

namespace Klein.Family
variable {p : ℕ} [Fact p.Prime] [Large p] [Mixed p]

theorem forbidden_common {a b c d : G p} (q : Quad a b c d) (x : X p)
    (b₁ : a • x = b • x) (c₁ : a • x = c • x) (d₁ : a • x = d • x) : False := by
  obtain ⟨r,rfl⟩ := MulAction.exists_smul_eq (G p) (base p) x
  let l := r⁻¹ * a⁻¹
  have eq (g : G p) (h : a • r • base p = g • r • base p) : ∃ i, el p i = l*g*r := by
    have m := (mem_base r (a⁻¹*g)).mpr ((diff_fix _ _ _).mpr h)
    change l*g*r ∈ H p
    simpa only [l,mul_assoc] using m
  obtain ⟨i,hi⟩ := eq b b₁
  obtain ⟨j,hj⟩ := eq c c₁
  obtain ⟨k,hk⟩ := eq d d₁
  have ha : l*a*r = 1 := by simp [l,mul_assoc]
  apply forbidden_in_H (p:=p) i j k
  simpa only [ha,← hi,← hj,← hk] using q.shift l r

theorem upper_four : RCLe (G p) (X p) 4 := by
  by_contra bad
  obtain ⟨n,big,⟨w⟩⟩ := failure_iff_circuit.mp bad
  let f : Fin 4 → Fin n := fun i => ⟨i.val,by omega⟩
  have inj : Function.Injective f := fun _ _ h => Fin.ext (congrArg (Fin.val (n:=n)) h)
  let u : Hole (G p) (X p) := ⟨w.g ∘ f,w.x ∘ f,w.y ∘ f,fun _ _ h => w.hit _ _ (inj.ne h),
    fun i => w.miss (f i)⟩
  let z : Fin n := ⟨4,big⟩
  have m (i : Fin 4) : u.g i • w.x z = w.y z :=
    w.hit (f i) z (by intro h; exact i.isLt.ne (congrArg Fin.val h))
  exact forbidden_common (hole_quad u) (w.x z) ((m 0).trans (m 1).symm)
    ((m 0).trans (m 2).symm) ((m 0).trans (m 3).symm)

theorem criterion_four : ExactFour (G p) (X p) ↔ SquareCase p := by
  constructor
  · intro h
    by_contra n
    exact h.2 (upper n)
  · exact fun s => ⟨upper_four,not_three_if_square s⟩

end Klein.Family
