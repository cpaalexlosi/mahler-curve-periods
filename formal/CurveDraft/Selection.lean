import Init

/-! Infinite selections for §§05–06 of the Chinese paper (no use of ST). -/
namespace CurveDraft.Selection

def Often (P : Nat → Prop) : Prop := ∀ b : Nat, ∃ n, b ≤ n ∧ P n

def Eventually (P : Nat → Prop) : Prop := ∃ b : Nat, ∀ n, b ≤ n → P n

def Rising (u : Nat → Nat) : Prop := ∀ i, u i < u (i + 1)

theorem Rising.ge {u : Nat → Nat} (h : Rising u) (i : Nat) : i ≤ u i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have := h i
    omega

theorem Rising.lt {u : Nat → Nat} (h : Rising u) {i j : Nat} (e : i < j) :
    u i < u j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have a := h j
    by_cases hj : i = j
    · rw [hj]; exact a
    · exact Nat.lt_trans (ih (by omega)) a

theorem Rising.comp {u v : Nat → Nat} (hu : Rising u) (hv : Rising v) :
    Rising (fun i => u (v i)) :=
  fun i => hu.lt (hv i)

theorem often_iff {P : Nat → Prop} : ¬ Often P ↔ Eventually (fun n => ¬ P n) := by
  unfold Often Eventually
  constructor
  · intro h
    apply Classical.byContradiction
    intro h'
    apply h
    intro b
    apply Classical.byContradiction
    intro h''
    apply h'
    refine ⟨b, fun n hn hp => h'' ⟨n,hn,hp⟩⟩
  · rintro ⟨b,h⟩ hp
    obtain ⟨n,hn,ht⟩ := hp b
    exact h n hn ht

theorem subseq_of_often {P : Nat → Prop} (h : Often P) :
    ∃ u, Rising u ∧ ∀ i, P (u i) := by
  let pick := fun b => Classical.choose (h b)
  have spec : ∀ b, b ≤ pick b ∧ P (pick b) :=
    fun b => Classical.choose_spec (h b)
  let u := Nat.rec (motive := fun _ => Nat) (pick 0) (fun _ v => pick (v+1))
  refine ⟨u, fun i => (spec (u i+1)).1, ?_⟩
  intro i
  cases i with
  | zero => exact (spec 0).2
  | succ i => exact (spec (u i+1)).2

variable {α : Type}

/-- No simultaneous countability assumption on the codomain of each row. -/
theorem stable_diagonal (F : Nat → Nat → α) :
    ∃ u, Rising u ∧ ∀ j,
      (∃ a, Eventually fun n => F j (u n) = a) ∨
      (∀ a, Eventually fun n => F j (u n) ≠ a) := by
  classical
  let H := fun (P : Nat → Prop) (j : Nat) =>
    ∃ a, Often (fun n => P n ∧ F j n = a)
  let step := fun (P : Nat → Prop) (j : Nat) =>
    if h : H P j then (fun n => P n ∧ F j n = Classical.choose h) else P
  have sub : ∀ P j n, step P j n → P n := by
    intro P j n
    dsimp [step]
    split
    · exact fun h => h.1
    · exact fun h => h
  have keep : ∀ P j, Often P → Often (step P j) := by
    intro P j hp
    dsimp [step]
    split
    · next h => exact Classical.choose_spec h
    · exact hp
  let row := Nat.rec (motive := fun _ => Nat → Prop) (fun _ => True)
    (fun j P => step P j)
  have large : ∀ j, Often (row j) := by
    intro j
    induction j with
    | zero => exact fun b => ⟨b, Nat.le_refl _, trivial⟩
    | succ j ih => exact keep (row j) j ih
  have nested : ∀ i j, i ≤ j → ∀ n, row j n → row i n := by
    intro i j hij
    induction hij with
    | refl => exact fun _ h => h
    | step _ ih => exact fun n h => ih n (sub (row _) _ n h)
  let pick := fun j b => Classical.choose (large j b)
  have spec : ∀ j b, b ≤ pick j b ∧ row j (pick j b) :=
    fun j b => Classical.choose_spec (large j b)
  let u := Nat.rec (motive := fun _ => Nat) (pick 0 0) (fun j v => pick (j+1) (v+1))
  have hu : Rising u := fun j => (spec (j+1) (u j+1)).1
  have mem : ∀ i, row i (u i) := by
    intro i
    cases i with
    | zero => exact (spec 0 0).2
    | succ i => exact (spec (i+1) (u i+1)).2
  refine ⟨u, hu, ?_⟩
  intro j
  by_cases h : H (row j) j
  · left
    refine ⟨Classical.choose h, j+1, ?_⟩
    intro n hn
    have e : step (row j) j (u n) := nested (j+1) n hn _ (mem n)
    dsimp [step] at e
    rw [dite_eq_left h] at e
    exact e.2
  · right
    intro a
    have no : ¬ Often (fun n => row j n ∧ F j n = a) :=
      fun he => h ⟨a,he⟩
    obtain ⟨b,hb⟩ := often_iff.mp no
    refine ⟨max b j, ?_⟩
    intro n hn eq
    have hge := hu.ge n
    exact hb (u n) (by omega) ⟨nested j n (by omega) _ (mem n),eq⟩

/-- A finite union of eventually avoided exceptional sets is eventually avoided. -/
theorem avoid_finite (L : List α) (hit : α → Nat → Prop)
    (sep : ∀ a ∈ L, ¬ Often (hit a)) :
    Eventually (fun i => ∀ a ∈ L, ¬ hit a i) := by
  induction L with
  | nil => exact ⟨0, fun _ _ a h => by cases h⟩
  | cons a L ih =>
    obtain ⟨n,hn⟩ := often_iff.mp (sep a List.mem_cons_self)
    obtain ⟨m,hm⟩ := ih (fun b h => sep b (List.mem_cons_of_mem _ h))
    refine ⟨max n m, ?_⟩
    intro i hi b hb
    rcases List.mem_cons.mp hb with e | h
    · subst b; exact hn i (by omega)
    · exact hm i (by omega) b h

theorem finite_pigeonhole (L : List α) (hit : α → Nat → Prop)
    (cover : Often (fun i => ∃ a ∈ L, hit a i)) :
    ∃ a ∈ L, Often (hit a) := by
  apply Classical.byContradiction
  intro h
  obtain ⟨m,hm⟩ := avoid_finite L hit (fun a ha ho => h ⟨a,ha,ho⟩)
  obtain ⟨i,hi,a,ha,hita⟩ := cover m
  exact hm i hi a ha hita

/-- A family of nonconstant monomials with stable fibres cannot have a
    nonzero power that is eventually constant if the root set is finite. -/
theorem saturated {x : Nat → α} {β : Type} (f : α → β)
    (stable : ∀ a, Often (fun n => x n = a) → Eventually (fun n => x n = a))
    (a : β) (roots : List α) (finite : ∀ b, f b = a → b ∈ roots)
    (h : Eventually (fun n => f (x n) = a)) :
    ∃ b, Eventually (fun n => x n = b) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨b,_,hb⟩ := finite_pigeonhole roots (fun b i => x i = b) (by
    intro t
    exact ⟨max t m, Nat.le_max_left .., x (max t m),
      finite _ (hm _ (Nat.le_max_right ..)), rfl⟩)
  exact ⟨b, stable b hb⟩

end CurveDraft.Selection
