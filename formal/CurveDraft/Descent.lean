import CurveDraft.Pivot
import CurveDraft.Amplification

/-!
An abstract, conditional version of the argument in sections 10–14.
It proves preservation of linear independence from explicit approximation
and subspace-frame inputs. No specific number field, completion, or family
of Mahler systems is declared here. In particular, this is NOT theorem A
for the actual fields appearing in the article.
-/
namespace CurveDraft.Descent

open CurveDraft.Pivot CurveDraft.Prefix CurveDraft.Amplification

variable {E : Type} [OfNat E 0] [OfNat E 1] [Add E] [Mul E]

/-- Think of close n x y as distance <= 2^(-n) for n>0, with close 0
unrestricted. Multiplication by a fixed scalar loses a bounded number
of bits. -/
structure Accuracy (E : Type) [OfNat E 0] [Add E] [Mul E] where
  close : Nat → E → E → Prop
  zero : ∀ n, close n 0 0
  weaken : ∀ {m n x y}, m ≤ n → close n x y → close m x y
  add : ∀ {n x y u v}, close n x y → close n u v →
    close (n-1) (x+u) (y+v)
  scale : ∀ a : E, ∃ b : Nat, ∀ {n x y}, close n x y →
    close (n-b) (a*x) (a*y)

abbrev lin (I : List Nat) (c x : Nat → E) :=
  total I (fun i => c i * x i)

def Indep (base : E → Prop) (I : List Nat) (x : Nat → E) : Prop :=
  ∀ c : Nat → E, (∀ i ∈ I, base (c i)) → lin I c x = 0 → ∀ i ∈ I, c i = 0

omit [OfNat E 1] in
theorem close_linear (a : Accuracy E) (I : List Nat) (c : Nat → E) :
    ∃ b : Nat, ∀ (n : Nat) (x y : Nat → E),
      (∀ i ∈ I, a.close n (x i) (y i)) →
      a.close (n-b) (lin I c x) (lin I c y) := by
  induction I with
  | nil => exact ⟨0,fun _ _ _ _ => a.zero _⟩
  | cons i I ih =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨e,he⟩ := a.scale (c i)
    refine ⟨max d e + 1,?_⟩
    intro n x y h
    have hi := he (h i List.mem_cons_self)
    have ht := hd n x y (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have si := a.weaken (show n-max d e ≤ n-e by omega) hi
    have st := a.weaken (show n-max d e ≤ n-d by omega) ht
    rw [show n-(max d e+1) = n-max d e-1 by omega]
    exact a.add si st

/-- Independent of whether the limiting linear form vanishes. For each
fixed precision choose approximants with the required bounds and a record
of the normalized proximity. The vector v is supposed nonzero.
The input is required for each finite tuple, not one coordinate at a time. -/
def Approximable (a : Accuracy E) (I : List Nat) (gamma v : Nat → E) : Prop :=
  ∃ D H : Nat, ∀ L : Nat, 0 < L →
    ∃ (F : Family) (U B N : Nat), HasFrames F ∧
      ∀ n, N ≤ n → ∃ (y : Nat → E) (s : Sample),
        F 1 L 0 s ∧
        (∀ i ∈ I, a.close (L*n) (y i) (v i)) ∧
        s.rank ≤ D ∧ s.height ≤ H*n+B ∧ s.units ≤ U*n+B ∧
        ∀ k, a.close k (lin I gamma y) 0 → k ≤ s.proximity+B

omit [OfNat E 1] in
theorem no_cancellation (a : Accuracy E) (I : List Nat) (gamma v : Nat → E)
    (h : Approximable a I gamma v) : lin I gamma v ≠ 0 := by
  obtain ⟨D,H,allL⟩ := h
  let L := D*H+1
  obtain ⟨F,U,B,N,frame,make⟩ := allL L (by unfold L; omega)
  obtain ⟨d,hd⟩ := close_linear a I gamma
  let q := H+U+1
  obtain ⟨K,bound⟩ := separation_of_frames frame 1 L 0 q (by unfold q; omega)
  let c := B+d
  let cap := q*(D*c)+c+c+K+q*c
  let n := N+cap+1
  obtain ⟨y,s,mem,hy,hr,hh,hu,prox⟩ := make n (by unfold n; omega)
  intro he
  have hclose := hd (L*n) y v hy
  rw [he] at hclose
  have hp := prox _ hclose
  have hprox : 1*L*n ≤ s.proximity+c := by
    rw [Nat.one_mul]
    unfold c
    omega
  have ht : s.height ≤ H*n+c := by unfold c; omega
  have hv : s.units ≤ U*n+c := by unfold c; omega
  have gt : D*H < 1*L := by rw [Nat.one_mul]; unfold L; omega
  have limit : n ≤ cap := separation_cap (q := q) rfl gt hr ht hv hprox (bound s mem)
  have : cap < n := by unfold n; omega
  exact Nat.not_lt_of_ge limit this

/-- A K-basis of the span of the finitely many coefficients in F. -/
def BasisExpansion (K F : E → Prop) : Prop :=
  ∀ (I : List Nat) (c : Nat → E), (∀ i ∈ I, F (c i)) →
    ∃ (J : List Nat) (gamma : Nat → E) (d : Nat → Nat → E),
      (∀ j ∈ J, F (gamma j)) ∧ Indep K J gamma ∧
      (∀ j ∈ J, ∀ i ∈ I, K (d j i)) ∧
      ∀ i ∈ I, c i = total J (fun j => gamma j * d j i)

/-- Every K-linear combination of the given values stays in the class. -/
def Closed (K M : E → Prop) : Prop :=
  ∀ (I : List Nat) (c x : Nat → E),
    (∀ i ∈ I, K (c i)) → (∀ i ∈ I, M (x i)) → M (lin I c x)

theorem change_basis (s : EvalLaws E) (I J : List Nat) (c x gamma : Nat → E)
    (d : Nat → Nat → E)
    (e : ∀ i ∈ I, c i = total J (fun j => gamma j * d j i)) :
    lin I c x = lin J gamma (fun j => lin I (d j) x) := by
  let f := fun i j => gamma j * (d j i * x i)
  calc
    _ = total I (fun i => total J (f i)) := by
      apply total_congr
      intro i hi
      rw [e i hi, s.mul_comm _ (x i), ← total_mul s]
      apply total_congr
      intro j _
      unfold f
      rw [s.mul_comm (x i), s.mul_assoc]
    _ = total J (fun j => total I (fun i => f i j)) := total_swap s I J f
    _ = _ := by
      apply total_congr
      intro j _
      exact total_mul s I (gamma j) (fun i => d j i*x i)

/-- The independence formulation of the tensor-product conclusion, under
the finite-dimensional algebra, simultaneous coding and frame hypotheses. -/
theorem preserve_independence (s : EvalLaws E) (a : Accuracy E)
    (K F M : E → Prop) (basis : BasisExpansion K F) (closed : Closed K M)
    (approx : ∀ (J : List Nat) (gamma v : Nat → E),
      (∀ j ∈ J, F (gamma j)) → Indep K J gamma → (∀ j ∈ J, M (v j)) →
      (∃ j ∈ J, v j ≠ 0) → Approximable a J gamma v)
    (I : List Nat) (x : Nat → E) (hx : ∀ i ∈ I, M (x i))
    (ind : Indep K I x) : Indep F I x := by
  intro c hc hz
  obtain ⟨J,g,d,hg,hind,hk,expand⟩ := basis I c hc
  let v := fun j => lin I (d j) x
  have hv : ∀ j ∈ J, M (v j) := fun j hj => closed I _ _ (hk j hj) hx
  have vanish : lin J g v = 0 := (change_basis s I J c x g d expand).symm.trans hz
  have vz : ∀ j ∈ J, v j = 0 := by
    intro j hj
    apply Classical.byContradiction
    intro hn
    exact no_cancellation a J g v (approx J g v hg hind hv ⟨j,hj,hn⟩) vanish
  intro i hi
  rw [expand i hi]
  apply total_zero s.zero_add
  intro j hj
  rw [ind (d j) (hk j hj) (vz j hj) i hi, s.mul_zero]

end CurveDraft.Descent
