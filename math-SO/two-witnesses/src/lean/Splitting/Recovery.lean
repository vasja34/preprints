import Splitting.Scale
namespace Splitting.Actions.Witness
open Scale

/-- The routes supply the noncommuting witnesses, independently of T. -/
theorem detect_center (E : Matrix → Prop) (m : Int) (hm : m ≠ 0)
    (up : E ⟨0,m,0,0⟩) (down : E ⟨0,0,m,0⟩) :
    ∃ P Q, E P ∧ E Q ∧ bracket P Q ≠ zero ∧
      ∀ T, ((∃ u, T = scalar u) ↔ ∀ R, E R → mul T R = mul R T) ∧
           ((∃ u, T = scalar u) ↔ mul T P = mul P T ∧ mul T Q = mul Q T) ∧
           ((∃ u, T = scalar u) ↔ ∃ U V, E U ∧ E V ∧ bracket U V ≠ zero ∧
              mul T U = mul U T ∧ mul T V = mul V T) := by
  let P : Matrix := ⟨0,m,0,0⟩
  let Q : Matrix := ⟨0,0,m,0⟩
  have c : bracket P Q ≠ zero := by
    intro eq
    have e := congrArg Matrix.xx eq
    exact Int.mul_ne_zero hm hm (by simpa [P,Q,bracket,mul,sub,zero] using e)
  refine ⟨P,Q,up,down,c,fun T => ?_⟩
  have all : (∃ u, T = scalar u) → ∀ R, E R → mul T R = mul R T := by
    rintro ⟨u,rfl⟩ R _
    exact scalar_commutes u R
  have back : mul T P = mul P T → mul T Q = mul Q T → ∃ u, T = scalar u :=
    fun h k => ⟨_,forced_scalar c h k⟩
  refine ⟨⟨all,fun h => back (h P up) (h Q down)⟩,⟨fun s => ⟨all s P up,all s Q down⟩,
    fun h => back h.1 h.2⟩,⟨fun s => ⟨P,Q,up,down,c,all s P up,all s Q down⟩,?_⟩⟩
  rintro ⟨U,V,_,_,nc,h,k⟩
  exact ⟨_,forced_scalar nc h k⟩

/-- Test the implication using an arbitrary space of responses. All closure
    assumptions say how to combine devices. None mentions a least orbit. -/
structure Access (X : Type) where
  zero : X
  join : X → X → X
  rev : X → X
  E : (X → X) → Prop
  ident : E id
  neutral : E (fun _ => zero)
  merge : ∀ f g, E f → E g → E (fun x => join (f x) (g x))
  opposite : ∀ f, E f → E (fun x => rev (f x))
  serial : ∀ f g, E f → E g → E (fun x => f (g x))

variable {X : Type}
def invariant (E : (X → X) → Prop) (H : X → Prop) :=
  ∀ f, E f → ∀ v, H v → H (f v)
def outcome (E : (X → X) → Prop) (v w : X) :=
  ∃ f, E f ∧ f v = w
def closedUnder (D : Access X) (H : X → Prop) :=
  H D.zero ∧ (∀ u v, H u → H v → H (D.join u v)) ∧ (∀ u, H u → H (D.rev u))

theorem recover_input (D : Access X) (v w : X) :
    outcome D.E v w ↔ ∀ H, closedUnder D H → invariant D.E H → H v → H w := by
  constructor
  · rintro ⟨f,h,rfl⟩ H _ s u
    exact s f h v u
  intro read
  apply read (outcome D.E v) _ _ ⟨id,D.ident,rfl⟩
  · refine ⟨⟨_,D.neutral,rfl⟩,?_,?_⟩
    · rintro _ _ ⟨f,h,rfl⟩ ⟨g,k,rfl⟩
      exact ⟨_,D.merge f g h k,rfl⟩
    · rintro _ ⟨f,h,rfl⟩
      exact ⟨_,D.opposite f h,rfl⟩
  · rintro f h _ ⟨g,k,rfl⟩
    exact ⟨_,D.serial f g h k,rfl⟩

theorem recover_stability (E : (X → X) → Prop) (H : X → Prop) :
    invariant E H ↔ ∀ v w, H v → outcome E v w → H w := by
  constructor
  · rintro h v _ hv ⟨f,k,rfl⟩
    exact h f k v hv
  · exact fun h f k v hv => h v _ hv ⟨f,k,rfl⟩

theorem identity_needed :
    let small := fun f : Bool → Bool => f = fun _ => false
    let big := fun f : Bool → Bool => small f ∨ f = id
    (∀ H, invariant small H ↔ invariant big H) ∧
       ¬ outcome small true true ∧ outcome big true true := by
  intro small big
  refine ⟨fun H => ?_,?_,⟨id,Or.inr rfl,rfl⟩⟩
  · refine ⟨?_,fun h f k v hv => h f (Or.inl k) v hv⟩
    rintro h f (k|rfl) v hv
    · exact h f k v hv
    · exact hv
  · rintro ⟨f,h,e⟩
    change f = (fun _ => false) at h
    rw [h] at e
    cases e
end Splitting.Actions.Witness
