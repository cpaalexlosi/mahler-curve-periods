import Init

/-!
Cardinality estimates in §§16–18. No choice of the actual factor graph
is hidden in the definitions: the graph construction from a stream and the
identities about its degree lists are separate inputs.
-/
namespace CurveDraft.Factors

/-- Select an admissible block length by telescoping, with no monotonicity
assumption on the complexity function of a finite word. -/
theorem choose_scale {n C : Nat} (hn : 2 ≤ n) (P : Nat → Nat) (small : P n ≤ C*n) :
    ∃ m, n ≤ 2*m ∧ m < n ∧ P (m+1) ≤ P m + 3*C := by
  apply Classical.byContradiction
  intro none
  let a := (n+1)/2
  have large : ∀ j, a ≤ j → j < n → P j + (3*C+1) ≤ P (j+1) := by
    intro j lo hi
    have rel : ¬ P (j+1) ≤ P j + 3*C :=
      fun hit => none ⟨j, by unfold a at lo; omega, hi, hit⟩
    omega
  have walk : ∀ k, a+k ≤ n → (3*C+1)*k ≤ P (a+k) := by
    intro k
    induction k with
    | zero => intro; simp
    | succ k ih =>
      intro hk
      have step := large (a+k) (by omega) (by omega)
      have base := ih (by omega)
      rw [Nat.mul_succ]
      change (3*C+1)*k + (3*C+1) ≤ P (a+k+1)
      omega
  have ha : a < n := by unfold a; omega
  have hlen : n ≤ 3*(n-a) := by unfold a; omega
  have last := walk (n-a) (by omega)
  rw [Nat.add_sub_of_le (Nat.le_of_lt ha), Nat.add_mul, Nat.one_mul] at last
  have low : C*n ≤ 3*C*(n-a) := by
    have h := Nat.mul_le_mul_left C hlen
    rw [← Nat.mul_assoc, Nat.mul_comm C 3] at h
    exact h
  omega

def zeros : List Nat → Nat
  | [] => 0
  | x::xs => (if x=0 then 1 else 0) + zeros xs

def extra : List Nat → Nat
  | [] => 0
  | x::xs => (x-1) + extra xs

def bad : List Nat → Nat
  | [] => 0
  | x::xs => (if x=1 then 0 else 1) + bad xs

theorem degree_identity (D : List Nat) :
    D.sum + zeros D = D.length + extra D ∧ bad D ≤ zeros D + extra D := by
  induction D with
  | nil => simp [zeros, extra, bad]
  | cons x xs ih =>
    simp only [zeros, extra, bad, List.sum_cons, List.length_cons]
    split <;> split <;> omega

/-- Given the two degree lists, one missing predecessor and one missing
successor are allowed. Both merges and branches are charged. -/
theorem marks {D E : List Nat} {C a b : Nat} (hc : 1 ≤ C)
    (sameV : D.length = E.length) (sameE : D.sum = E.sum)
    (gain : D.sum ≤ D.length + 3*C) (iz : zeros D ≤ 1) (oz : zeros E ≤ 1)
    (marked : a ≤ 2 + bad D + bad E) (depart : b ≤ a + extra E) :
    a ≤ 12*C ∧ b ≤ 16*C := by
  have hd := degree_identity D
  have he := degree_identity E
  omega

/-- The last chunk of a path can be shorter. A zero-length entry, if
present, is counted once, so this is still an upper bound. -/
def pieces (n : Nat) : List Nat → Nat
  | [] => 0
  | l::ls => ((l-1)/n + 1) + pieces n ls

theorem pieces_cost (lengths : List Nat) (n : Nat) :
    pieces n lengths * n ≤ lengths.sum + lengths.length * n := by
  induction lengths with
  | nil => simp [pieces]
  | cons l ls ih =>
    have h := Nat.div_mul_le_self (l-1) n
    simp only [pieces, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Total dictionary cost for the disjoint list of path types, a terminal
block, and at most one periodic phase per mark. -/
theorem dictionary {n C a b : Nat} (hn : 0 < n) (hc : 1 ≤ C)
    (lengths : List Nat) (mass : lengths.sum ≤ (C+1)*n)
    (types : lengths.length ≤ b) (hm : a ≤ 12*C) (hb : b ≤ 16*C) :
    pieces n lengths ≤ 18*C ∧ pieces n lengths + 1 + a ≤ 31*C := by
  have h : pieces n lengths ≤ C+1+16*C := by
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [Nat.add_mul (C+1)]
    refine Nat.le_trans (pieces_cost lengths n) ?_
    exact Nat.add_le_add mass (Nat.mul_le_mul_right _ (Nat.le_trans types hb))
  omega

/-- A finite word admits the following bounds once its block graph is
represented by two degree lists and edge-disjoint path types. -/
theorem rank_from_block_data {n C : Nat} (hn : 2 ≤ n) (hc : 1 ≤ C)
    (P : Nat → Nat) (small : P n ≤ C*n)
    (extend : ∀ j, j ≤ n → P j ≤ P n + (n-j)) :
    ∃ m, n ≤ 2*m ∧ m < n ∧ P (m+1) ≤ P m + 3*C ∧
      ∀ (D E lengths : List Nat) (a b : Nat),
      D.length = P m → E.length = P m → D.sum = P (m+1) → E.sum = P (m+1) →
      zeros D ≤ 1 → zeros E ≤ 1 → a ≤ 2 + bad D + bad E →
      b ≤ a + extra E → lengths.length ≤ b → lengths.sum ≤ P (m+1) →
      a ≤ 12*C ∧ b ≤ 16*C ∧ pieces n lengths + 1 + a ≤ 31*C := by
  obtain ⟨m,lo,hi,gain⟩ := choose_scale hn P small
  refine ⟨m,lo,hi,gain,?_⟩
  intro D E lengths a b di eo si so iz oz marked depart types mass
  obtain ⟨hm,hb⟩ := marks hc (di.trans eo.symm) (si.trans so.symm)
    (by rw [si,di]; exact gain) iz oz marked depart
  have e := extend (m+1) hi
  have volume : lengths.sum ≤ (C+1)*n := by rw [Nat.add_mul,Nat.one_mul]; omega
  exact ⟨hm,hb,(dictionary (by omega) hc lengths volume types hm hb).2⟩

end CurveDraft.Factors
