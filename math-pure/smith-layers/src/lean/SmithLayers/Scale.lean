module

public import SmithLayers.Five
public import SmithLayers.Lattice
@[expose] public section
namespace SmithLayers
namespace Five
variable {G : Type*} [AddCommGroup G]

theorem split_ten (m : ℕ) (h : m.Coprime 10) (x : G) :
    (m.gcdA 10) • (m • x) + (m.gcdB 10) • (10 • x) = x := by
  have b := Nat.gcd_eq_gcd_ab m 10
  rw [h.gcd_eq_one,Int.natCast_one,mul_comm (m:ℤ),mul_comm ((10:ℕ):ℤ)] at b
  have e := congrArg (fun t : ℤ => t • x) b.symm
  simpa only [add_smul,mul_smul,natCast_zsmul,one_smul] using e

/-- After isolating the two fives, the two remaining relations are the
    columns of the scaled block. This parametrization is unique even with torsion. -/
theorem cyclic_block (m : ℕ) (h : m.Coprime 10) (y w : G) :
    (30 • y = 0 ∧ 20 • y + m • w = 0) ↔
    ∃! v : G, y = m • v ∧ w = 10 • v ∧ (30*m) • v = 0 := by
  have split (v : G) := split_ten m h v
  constructor
  · rintro ⟨a,b⟩
    have eq : 10 • y = m • w := by
      have e : 10 • y = 30 • y - 20 • y := by abel
      rw [e,a,zero_sub]
      exact (neg_eq_iff_add_eq_zero.mpr b)
    let v := (m.gcdA 10) • y + (m.gcdB 10) • w
    have f : y = m • v := by
      unfold v
      rw [smul_add,smul_comm m (m.gcdA 10),smul_comm m (m.gcdB 10),← eq,split]
    have g : w = 10 • v := by
      unfold v
      rw [smul_add,smul_comm (10:ℕ) (m.gcdA 10),smul_comm (10:ℕ) (m.gcdB 10),eq,split]
    refine ⟨v,⟨f,g,by rw [mul_smul,← f,a]⟩,?_⟩
    rintro u ⟨s,t,_⟩
    unfold v
    rw [s,t,split]
  · rintro ⟨u,⟨rfl,rfl,a⟩,_⟩
    rw [mul_smul] at a
    refine ⟨a,?_⟩
    rw [smul_comm m (10:ℕ),← add_smul]
    exact a

theorem scaled_relations (a : ℕ) (y w : G) :
    (30 • y = 0 ∧ 20 • y + 3^(a+1) • w = 0) ↔
    ∃! v : G, y = 3^(a+1) • v ∧ w = 10 • v ∧ (90*3^a) • v = 0 := by
  rw [cyclic_block (3^(a+1)) ((by decide : Nat.Coprime 10 3).pow_right (a+1)).symm,
    show 30*3^(a+1)=90*3^a by ring]

end Five
end SmithLayers
