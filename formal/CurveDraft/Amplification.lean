import CurveDraft.Selection
import CurveDraft.Prefix

/-!
Discrete cost bridge for §§04–11. All logarithms here are integer budgets;
rounding and the passage from the number-field norms to these budgets are
EXTERNAL obligations. The proof does not import, assert, or emulate ST.
It separates the shape of an exceptional-set theorem from its arithmetic
instance. Costs of either sign are represented by a difference pos - neg.
-/
namespace CurveDraft.Amplification

open CurveDraft.Selection CurveDraft.Prefix

/-- Exact finite-box estimate. The surplus after multiplication by x
is bounded independently of x as a multiple of x^f. -/
theorem box_power (x a f : Nat) (hx : 1 ≤ x) :
    x * (x+a)^f ≤ (x+(1+a)^f) * x^f := by
  induction f with
  | zero => simp
  | succ f ih =>
    have hp : (x+a)^f ≤ (1+a)^f * x^f := by
      rw [← Nat.mul_pow]
      apply Nat.pow_le_pow_left
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right a hx) _
    calc
      _ = x * (x+a)^f * x + x * ((x+a)^f * a) := by
        rw [Nat.pow_succ, Nat.mul_add, Nat.mul_add, Nat.mul_assoc x ((x+a)^f) x]
      _ ≤ (x+(1+a)^f) * x^f * x + x * (((1+a)^f * x^f) * a) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp))
      _ = (x+(1+a)^f*(1+a)) * (x^f*x) := by
        rw [Nat.mul_add ((1+a)^f), Nat.mul_one, ← Nat.add_assoc,
            Nat.add_mul (x + (1+a)^f)]
        congr 1 <;> ac_rfl
      _ = _ := by rw [Nat.pow_succ, Nat.pow_succ]

/-- For shifts in [-c,c]^f, choose the small box BEFORE using the
exceptional-subspace input; b is the number of shifted rows. -/
theorem boxes (q k f c : Nat) :
    ∃ t, 0 < (2*t+1)^f ∧
      2*q*(k*(2*(t+c)+1)^f) ≤ (2*q*k+1)*(2*t+1)^f := by
  let a := 2*c
  let t := 2*q*k*(1+a)^f
  let x := 2*t+1
  have hx : 1 ≤ x := by unfold x; omega
  have ht : t ≤ x := by unfold x; omega
  refine ⟨t, Nat.pow_pos hx, ?_⟩
  have eq : 2*(t+c)+1=x+a := by unfold x a; omega
  rw [eq, ← Nat.mul_assoc (2*q) k]
  change 2*q*k*(x+a)^f ≤ (2*q*k+1)*x^f
  apply Nat.le_of_mul_le_mul_left _ hx
  calc
    _ = 2*q*k*(x*(x+a)^f) := by ac_rfl
    _ ≤ 2*q*k*((x+(1+a)^f)*x^f) := Nat.mul_le_mul_left _ (box_power x a f hx)
    _ = (2*q*k*x+t)*x^f := by unfold t; rw [← Nat.mul_assoc, Nat.mul_add]
    _ ≤ (2*q*k*x+x)*x^f := Nat.mul_le_mul_right _ (Nat.add_le_add_left ht _)
    _ = x*((2*q*k+1)*x^f) := by rw [← Nat.mul_assoc x, Nat.mul_add x, Nat.mul_one]; ac_rfl

/-- The exact inequality after replacing b rows. No division is needed.
upper: cost ≤ N h + b K - b proximity.
lower: cost ≥ -h(Z) / (2 q m), from avoiding finitely many subspaces.
h(Z) ≤ m (h+u+1). -/
theorem cost_bound (h u g N b q m K pos neg : Nat)
    (hb : 0 < b) (hm : 0 < m)
    (r : Nat) (size : 2*q*N ≤ (2*q*r+1)*b)
    (upper : pos + b*g ≤ neg + N*h + b*K)
    (lower : 2*q*m*neg ≤ 2*q*m*pos + m*(h+u+1)) :
    q*g ≤ q*(r*h)+h+u+(q*K+1) := by
  have budget : 2*q*m*(N*h) ≤ (m*b)*(2*q*r+1)*h := by
    calc
      _ = m*(2*q*N)*h := by ac_rfl
      _ ≤ m*((2*q*r+1)*b)*h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ size)
      _ = _ := by ac_rfl
  have base : 2*q*m*(b*g) ≤ 2*q*m*(N*h)+2*q*m*(b*K)+m*(h+u+1) := by
    have v := Nat.mul_le_mul_left (2*q*m) upper
    rw [Nat.mul_add, Nat.mul_add (2*q*m) (neg + N*h), Nat.mul_add (2*q*m) neg] at v
    omega
  have eq1 : 2*q*m*(b*g) = (m*b)*(2*(q*g)) := by ac_rfl
  have eq2 : 2*q*m*(b*K) = (m*b)*(2*(q*K)) := by ac_rfl
  have eq3 : (m*b)*(2*q*r+1)*h = (m*b)*(2*(q*(r*h))+h) := by
    rw [Nat.mul_assoc (m*b), Nat.add_mul, Nat.one_mul]
    congr 1
    congr 1 <;> ac_rfl
  have rem : m*(h+u+1) ≤ m*b*(h+u+1) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hb)
  rw [eq1,eq2] at base
  rw [eq3] at budget
  have scaled : (m*b)*(2*(q*g)) ≤
      (m*b)*((2*(q*(r*h))+h)+2*(q*K)+(h+u+1)) := by
    rw [Nat.mul_add (m*b) _ (h+u+1), Nat.mul_add (m*b) _ (2*(q*K))]
    omega
  have := Nat.le_of_mul_le_mul_left scaled (Nat.mul_pos hm hb)
  omega

/-- An abstract input for *one* frame on an arbitrary ambient point type.
No number-field implementation of this interface is postulated here. -/
structure Frame (V : Type) where
  height : V → Nat
  pos : V → Nat
  neg : V → Nat
  exceptional : (V → Prop) → Prop

def Covers {V : Type} (f : Frame V) : Prop :=
  ∀ a : Nat, 0 < a → ∃ sets : List (V → Prop),
    (∀ P ∈ sets, f.exceptional P) ∧
    ∀ z, a*f.pos z + f.height z < a*f.neg z → ∃ P ∈ sets, P z

/-- The shifted coordinate sequence misses every fixed exceptional set.
This is a separate hypothesis from Covers, not a consequence of it. -/
def Nondegenerate {V : Type} (f : Frame V) (z : Nat → V) : Prop :=
  ∀ P, f.exceptional P → ¬ Often (fun i => P (z i))

theorem lower_from_cover {V : Type} (f : Frame V) (z : Nat → V)
    (st : Covers f) (nd : Nondegenerate f z)
    (a : Nat) (ha : 0 < a) :
    Eventually (fun i => a*f.neg (z i) ≤ a*f.pos (z i) + f.height (z i)) := by
  obtain ⟨sets,proper,cover⟩ := st a ha
  obtain ⟨n,hn⟩ := avoid_finite sets (fun P i => P (z i))
    (fun P hp => nd P (proper P hp))
  refine ⟨n, fun i hi => Nat.le_of_not_gt ?_⟩
  intro contra
  obtain ⟨P,hp,hz⟩ := cover (z i) contra
  exact hn i hi P hp hz

/-- What an arithmetic construction must deliver. It is *not* supplied
by declaring the paper's separation bound. It includes an ordinary
exceptional-set input and the two height/product estimates for the
actual transformed vector. The box may depend on q and the subsequence. -/
def HasFrames (F : Family) : Prop :=
  ∀ C L R q, 0 < q → ∀ s : Nat → Sample, (∀ n, F C L R (s n)) →
    ∃ (V : Type) (f : Frame V) (z : Nat → V) (u : Nat → Nat)
      (m K N b : Nat),
      Covers f ∧ Nondegenerate f z ∧ Rising u ∧ 0 < b ∧ 0 < m ∧
      ∀ i, let y := s (u i);
        (2*q*N ≤ (2*q*y.rank+1)*b) ∧
        f.height (z i) ≤ m*(y.height+y.units+1) ∧
        f.pos (z i) + b*y.proximity ≤ f.neg (z i)+N*y.height+b*K

/-- The contradiction is uniform in the sample, though the frame itself
may depend on an entire sequence. -/
theorem separation_of_frames {F : Family} (hf : HasFrames F) : Separation F := by
  intro C L R q hq
  apply Classical.byContradiction
  intro hno
  have bad : ∀ i, ∃ y, F C L R y ∧
      q*(y.rank*y.height)+y.height+y.units+i < q*y.proximity := by
    intro i
    apply Classical.byContradiction
    intro he
    exact hno ⟨i, fun y hy => Nat.le_of_not_gt (fun h => he ⟨y,hy,h⟩)⟩
  let s := fun i => Classical.choose (bad i)
  have hs : ∀ i, F C L R (s i) := fun i => (Classical.choose_spec (bad i)).1
  obtain ⟨V,f,z,u,m,K,N,b,st,nd,hu,hb,hm,est⟩ := hf C L R q hq s hs
  have hp : 0 < 2*q*m := Nat.mul_pos (Nat.mul_pos (by decide) hq) hm
  obtain ⟨n,hn⟩ := lower_from_cover f z st nd _ hp
  let i := n+q*K+1
  let y := s (u i)
  have hlow := hn i (by unfold i; omega)
  obtain ⟨size,hh,upper⟩ := est i
  have bound := cost_bound y.height y.units y.proximity N b q m K
    (f.pos (z i)) (f.neg (z i)) hb hm y.rank size upper
    (Nat.le_trans hlow (Nat.add_le_add_left hh _))
  have tooBig : q*(y.rank*y.height)+y.height+y.units+u i < q*y.proximity :=
    (Classical.choose_spec (bad (u i))).2
  have huge := hu.ge i
  have large : q*K+1 ≤ u i := Nat.le_trans (show q*K+1 ≤ i from by unfold i; omega) huge
  omega

theorem prefix_from_frames {F : Family} {α : Type} [DecidableEq α]
    {x : Word α} {r d H : Nat}
    (hf : HasFrames F)
    (code : ∀ C L, 0 < C → 2 ≤ L → Coding F x C L (r*(1+31*C)^d) H 1) :
    ∃ A : Nat, 2 ≤ A ∧ ∀ C, 0 < C → Escapes x C (A*C^d) :=
  theoremB (separation_of_frames hf) code

theorem mixed_from_frames {F : Family} {α : Type} [DecidableEq α]
    {x : Word α} (hf : HasFrames F)
    (code : ∀ C L, 0 < C → 2 ≤ L → Coding F x C L (mixedRank C) 9 2) :
    ∀ C, 0 < C → Escapes x C (3000*C^2) :=
  mixed_example (separation_of_frames hf) code

end CurveDraft.Amplification
