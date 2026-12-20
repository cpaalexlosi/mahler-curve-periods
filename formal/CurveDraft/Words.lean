import Std

/-!
Finite words at a single scale, §§16–18 of mahler-periods.md.

Only values at valid positions are used. A word is represented by a function
on natural indices, with no restriction on its padding beyond the finite word.
An absolute periodic sequence on ℕ also specifies all negative positions
uniquely by periodicity. This avoids integer remainder conventions.
-/
namespace CurveDraft.Words

abbrev Word (α : Type) := Nat → α

variable {α : Type}

def block (w : Word α) (s m : Nat) : Fin m → α :=
  fun j => w (s + j.val)

def shift (w : Word α) (s : Nat) : Word α := fun i => w (s + i)

def Periodic (w : Word α) (p : Nat) : Prop := ∀ i, w (i + p) = w i

variable {u v : Word α} {p q s m : Nat}

theorem Periodic.shifted (hu : Periodic u p) (s : Nat) : Periodic (shift u s) p := by
  intro i
  simp only [shift, ← Nat.add_assoc]
  exact hu _

theorem Periodic.multiple (hu : Periodic u p) (k : Nat) : Periodic u (k * p) := by
  intro i
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, hu _, ih]

/-- With one period already in common, a full period of agreement suffices. -/
theorem same_period (hp : 0 < p) (hu : Periodic u p) (hv : Periodic v p)
    (h : ∀ i, i < p → u i = v i) : u = v := by
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i < p
    · exact h i hi
    · have e := ih (i - p) (by omega)
      calc
        u i = u (i - p + p) := by rw [Nat.sub_add_cancel (by omega : p ≤ i)]
        _ = v (i - p + p) := by rw [hu _, hv _, e]
        _ = v i := by rw [Nat.sub_add_cancel (by omega : p ≤ i)]

/-- On an overlap of length p+q, translation by q preserves the p-periodic
word on all p residues. Consequently it preserves that word everywhere. -/
theorem overlap (hp : 0 < p) (hq : 0 < q) (hu : Periodic u p) (hv : Periodic v q)
    (h : ∀ i, i < p + q → u i = v i) : u = v := by
  have e : shift u q = u := by
    apply same_period hp (hu.shifted q) hu
    intro i hi
    unfold shift
    rw [Nat.add_comm q i, h (i + q) (by omega), hv i, h i (by omega)]
  have huq : Periodic u q := by
    intro i
    rw [Nat.add_comm]
    exact congrFun e i
  exact same_period hq huq hv (fun i hi => h i (by omega))

/-- Rewind a periodic sequence by s places without using negative indices. -/
def rewind (w : Word α) (p s : Nat) := shift w (s * (p - 1))

theorem rewind_shift (hp : 0 < p) (hu : Periodic u p) (s : Nat) :
    shift (rewind u p s) s = u := by
  funext i
  have ha : s * (p - 1) + s = s * p := by
    rw [← Nat.mul_succ, show (p - 1).succ = p by omega]
  simp only [shift, rewind, ← Nat.add_assoc, ha]
  rw [Nat.add_comm]
  exact hu.multiple s i

theorem overlap_at (hp : 0 < p) (hq : 0 < q) (hu : Periodic u p) (hv : Periodic v q)
    (s : Nat) (h : ∀ i, i < p + q → u (s + i) = v (s + i)) : u = v := by
  have e := overlap hp hq (hu.shifted s) (hv.shifted s) h
  have hup : Periodic u (p * q) := by rw [Nat.mul_comm]; exact hu.multiple q
  have hvp := hv.multiple p
  have he (w : Word α) (hw : Periodic w (p * q)) :
      rewind (shift w s) (p * q) s = w := by
    funext i
    simp only [shift, rewind, ← Nat.add_assoc]
    rw [Nat.add_comm s (s * (p * q - 1))]
    have h' := congrFun (rewind_shift (Nat.mul_pos hp hq) hw s) i
    simpa only [shift, rewind, ← Nat.add_assoc] using h'
  exact (he u hup).symm.trans ((congrArg (fun w => rewind w (p*q) s) e).trans (he v hvp))

/-- Starting at a repeated block produces an actual periodic extension. -/
def extend (w : Word α) (p : Nat) : Word α := fun i => w (i % p)

theorem extend_periodic (w : Word α) (p : Nat) : Periodic (extend w p) p := by
  intro i
  simp only [extend, Nat.add_mod_right]

theorem extend_eq (hp : 0 < p) (h : ∀ i, i < m → u (i + p) = u i) :
    ∀ i, i < m + p → extend u p i = u i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases ht : i < p
    · simp only [extend, Nat.mod_eq_of_lt ht]
    · have e := ih (i - p) (by omega) (by omega)
      calc
        extend u p i = extend u p (i - p + p) := by rw [Nat.sub_add_cancel (by omega : p ≤ i)]
        _ = u (i - p + p) := by rw [extend_periodic _ _ _, h _ (by omega), e]
        _ = u i := by rw [Nat.sub_add_cancel (by omega : p ≤ i)]

def SameOrbit (u v : Word α) : Prop := ∃ i j, shift u i = shift v j

theorem same_phase_of_block (hu : Periodic u p) (hv : Periodic v q)
    (hp : 0 < p) (hq : 0 < q) (hm : p + q ≤ m)
    {i j : Nat} (he : block u i m = block v j m) : shift u i = shift v j := by
  apply overlap hp hq (hu.shifted i) (hv.shifted j)
  intro t ht
  exact congrFun he ⟨t, by omega⟩

/-! ## Counting marked departures -/

private theorem distinct_bound {xs ys : List α} (hx : xs.Nodup)
    (h : ∀ z, z ∈ xs → z ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨l, r, rfl⟩ := List.append_of_mem (h x (by simp))
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp hx
    have hs : ∀ z, z ∈ xs → z ∈ l ++ r := by
      intro z hz
      have he : z ≠ x := by intro he; subst z; contradiction
      have hh := h z (by simp [hz])
      simpa [he] using hh
    have hle := ih hd hs
    simp at hle ⊢
    omega

def slice (f : Nat → α) : Nat → Nat → List α
  | _, 0 => []
  | i, k + 1 => f i :: slice f (i + 1) k

theorem length_slice (f : Nat → α) (a k : Nat) : (slice f a k).length = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [slice, ih]

theorem mem_slice {f : Nat → α} {a k : Nat} {z : α} :
    z ∈ slice f a k ↔ ∃ i, a ≤ i ∧ i < a + k ∧ z = f i := by
  induction k generalizing a with
  | zero => simp [slice]; omega
  | succ k ih =>
    rw [slice, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, h1, h2, h3⟩)
      · exact ⟨a, by omega, by omega, h⟩
      · exact ⟨i, by omega, by omega, h3⟩
    · rintro ⟨i, h1, h2, h3⟩
      by_cases he : i = a
      · left; exact he ▸ h3
      · right; exact ⟨i, by omega, by omega, h3⟩

def Distinct (f : Nat → α) (a b : Nat) : Prop :=
  ∀ i j, a ≤ i → i < j → j < b → f i ≠ f j

theorem nodup_slice {f : Nat → α} {a k : Nat} (hd : Distinct f a (a + k)) :
    (slice f a k).Nodup := by
  induction k generalizing a with
  | zero => simp [slice]
  | succ k ih =>
    rw [slice, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨j, h1, h2, he⟩ := mem_slice.mp h
      exact hd a j (by omega) (by omega) (by omega) he
    · exact ih (fun i j hi hj hj' => hd i j (by omega) hj (by omega))

/-- Find a repeated pair whose departing labels are distinct. Taking the
first prefix with a repeat gives exactly the property needed for the sum. -/
theorem extract_repeat {f : Nat → α} {a k : Nat} (hd : ¬Distinct f a (a + k)) :
    ∃ i j, a ≤ i ∧ i < j ∧ j < a + k ∧ f i = f j ∧ Distinct f i j := by
  induction k with
  | zero =>
    exact False.elim (hd (by intro i j hi hj hj'; omega))
  | succ k ih =>
    by_cases he : Distinct f a (a + k)
    · apply Classical.byContradiction
      intro h
      apply hd
      intro i j hi hj hj' hij
      apply h
      refine ⟨i, j, hi, hj, hj', hij, ?_⟩
      intro x y hx hy hy'
      exact he x y (by omega) hy (by omega)
    · obtain ⟨i,j,h1,h2,h3,h4,h5⟩ := ih he
      exact ⟨i,j,h1,h2,by omega,h4,h5⟩

/-- A finite dictionary of marks shared by *all* short runs of this word. -/
structure System (α : Type) (m A : Nat) where
  w : Word α
  marks : List (Fin m → α)
  size : marks.length ≤ A
  positive : 0 < A

variable {A : Nat} {S : System α m A}

structure Run (S : System α m A) where
  count : Nat
  pos : Nat → Nat
  increasing : ∀ i, i < count → pos i < pos (i+1)
  short : ∀ i, i < count → (pos (i+1) - pos i) * (4*A) < m
  marked : ∀ i, i ≤ count → block S.w (pos i) m ∈ S.marks

def Run.label (r : Run S) (i : Nat) := block S.w (r.pos i) m

theorem Run.strict (r : Run S) {i j : Nat} (h : i < j) (hj : j ≤ r.count) :
    r.pos i < r.pos j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have ht := r.increasing j (by omega)
    by_cases he : i = j
    · exact he.symm ▸ ht
    · exact Nat.lt_trans (ih (by omega) (by omega)) ht

theorem Run.mono (r : Run S) {i j : Nat} (h : i ≤ j) (hj : j ≤ r.count) :
    r.pos i ≤ r.pos j := by
  rcases Nat.eq_or_lt_of_le h with he | he
  · exact Nat.le_of_eq (congrArg r.pos he)
  · exact Nat.le_of_lt (r.strict he hj)

theorem Run.span (r : Run S) {i k : Nat} (h : i + k ≤ r.count) :
    (r.pos (i+k) - r.pos i) * (4*A) ≤ k * m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := r.short (i+k) (by omega)
    have hm := r.mono (i := i) (j := i+k) (by omega) (by omega)
    have ht := r.increasing (i+k) (by omega)
    rw [← Nat.add_assoc, show r.pos (i + k + 1) - r.pos i =
        (r.pos (i + k) - r.pos i) + (r.pos (i+k+1) - r.pos (i+k)) by omega,
        Nat.add_mul, Nat.succ_mul k m]
    omega

private theorem small_span {d k : Nat} (hA : 0 < A) (hk : k ≤ A)
    (hd : d * (4*A) ≤ k*m) : d*4 ≤ m := by
  apply Nat.le_of_mul_le_mul_right _ hA
  rw [Nat.mul_assoc, Nat.mul_comm m A]
  exact Nat.le_trans hd (Nat.mul_le_mul_right m hk)

theorem Run.nearby (r : Run S) {i j : Nat} (h : i ≤ j) (hj : j ≤ r.count)
    (hlen : j ≤ i + A) : (r.pos j - r.pos i) * 4 ≤ m := by
  have hh := r.span (i := i) (k := j-i) (by omega)
  rw [Nat.add_sub_of_le h] at hh
  exact small_span S.positive (by omega : j - i ≤ A) hh

/-- A witness records actual positions in the word. Different witnesses may
belong to different runs. The budget needs no bound on the number of runs. -/
structure Witness (S : System α m A) where
  pos : Nat → Nat
  k : Nat
  nonempty : 0 < k
  few : k ≤ A
  strict : ∀ i j, i < j → j ≤ k → pos i < pos j
  short : (pos k - pos 0) * (4*A) ≤ k*m
  repeated : block S.w (pos 0) m = block S.w (pos k) m
  distinct : Distinct (fun i => block S.w (pos i) m) 0 k
  marked : ∀ i, i < k → block S.w (pos i) m ∈ S.marks

def Witness.start (x : Witness S) := x.pos 0
def Witness.period (x : Witness S) := x.pos x.k - x.start
def Witness.seq (x : Witness S) :=
  rewind (extend (shift S.w x.start) x.period) x.period x.start
def Witness.departures (x : Witness S) :=
  slice (fun i => block S.w (x.pos i) m) 0 x.k

theorem Run.window (r : Run S) (a : Nat) (ha : a + A ≤ r.count) :
    ∃ (i : Nat) (x : Witness S), a ≤ i ∧ i < a + A ∧ x.start = r.pos i := by
  have hdup : ¬Distinct r.label a (a + (A+1)) := by
    intro hd
    have hs : ∀ z, z ∈ slice r.label a (A+1) → z ∈ S.marks := by
      intro z hz
      obtain ⟨i, h1, h2, rfl⟩ := mem_slice.mp hz
      exact r.marked i (by omega)
    have hle := Nat.le_trans (distinct_bound (nodup_slice hd) hs) S.size
    rw [length_slice] at hle
    omega
  obtain ⟨i,j,h1,h2,h3,he,hd⟩ := extract_repeat hdup
  have hsum : i + (j-i) = j := by omega
  let x : Witness S := {
    pos := fun t => r.pos (i+t)
    k := j-i
    nonempty := by omega
    few := by omega
    strict := by
      intro a b h h'
      exact r.strict (by omega : i + a < i + b) (by omega)
    short := r.span (i := i) (k := j-i) (by omega)
    repeated := by
      change r.label i = r.label (i + (j-i))
      rw [hsum]
      exact he
    distinct := by
      intro a b h h' h''
      exact hd (i+a) (i+b) (by omega) (by omega) (by omega)
    marked := by
      intro t ht
      exact r.marked (i+t) (by omega)
  }
  exact ⟨i,x,h1,by omega,rfl⟩


theorem Witness.period_pos (x : Witness S) : 0 < x.period := by
  exact Nat.sub_pos_of_lt (x.strict _ _ x.nonempty (Nat.le_refl _))

theorem Witness.small (x : Witness S) : x.period * 4 ≤ m :=
  small_span S.positive x.few x.short

theorem Witness.periodic (x : Witness S) : Periodic x.seq x.period :=
  (extend_periodic _ _).shifted _

theorem Witness.end_eq (x : Witness S) : x.start + x.period = x.pos x.k := by
  have h : x.start < x.pos x.k := x.strict _ _ x.nonempty (Nat.le_refl _)
  unfold period
  omega

/-- The extension agrees with every letter in the entire window m+d. -/
theorem Witness.agrees (x : Witness S) (i : Nat) (hi : x.start ≤ i)
    (hj : i < x.start + x.period + m) : x.seq i = S.w i := by
  have he : ∀ t, t < m → shift S.w x.start (t + x.period) = shift S.w x.start t := by
    intro t ht
    unfold shift
    rw [Nat.add_comm t x.period, ← Nat.add_assoc, x.end_eq]
    exact (congrFun x.repeated ⟨t, ht⟩).symm
  have h0 : shift x.seq x.start = extend (shift S.w x.start) x.period :=
    rewind_shift x.period_pos (extend_periodic _ _) _
  have e := congrFun h0 (i - x.start)
  rw [extend_eq x.period_pos he _ (by omega)] at e
  simpa only [shift, Nat.add_sub_of_le hi] using e

theorem Witness.departure_block (x : Witness S) {z : Fin m → α} (hz : z ∈ x.departures) :
    ∃ i, z = block x.seq i m := by
  obtain ⟨i, _, hi, he⟩ := mem_slice.mp hz
  change i < 0 + x.k at hi
  have h1 : x.start ≤ x.pos i := by
    by_cases h : i = 0
    · subst i; exact Nat.le_refl _
    · exact Nat.le_of_lt (x.strict 0 i (by omega) (by omega))
  have h2 := x.strict i x.k (by omega) (Nat.le_refl _)
  refine ⟨x.pos i, he.trans ?_⟩
  funext j
  exact (x.agrees (x.pos i + j.val) (by omega) (by rw [x.end_eq]; omega)).symm

theorem Witness.phase_unique (x y : Witness S) {i j : Nat}
    (h : block x.seq i m = block y.seq j m) : shift x.seq i = shift y.seq j := by
  have h1 := x.small
  have h2 := y.small
  exact same_phase_of_block x.periodic y.periodic x.period_pos y.period_pos (by omega) h

/-- If two classes had even one departure in common, their phases there
would coincide. This applies across arbitrary runs of the same word. -/
theorem Witness.disjoint (x y : Witness S) (h : ¬SameOrbit x.seq y.seq)
    (z : Fin m → α) (hx : z ∈ x.departures) (hy : z ∈ y.departures) : False := by
  obtain ⟨i, hi⟩ := x.departure_block hx
  obtain ⟨j, hj⟩ := y.departure_block hy
  exact h ⟨i,j,x.phase_unique y (hi.symm.trans hj)⟩

theorem Witness.join (x y : Witness S) (h : (y.start - x.start)*4 ≤ m)
    (h' : (x.start - y.start)*4 ≤ m) : x.seq = y.seq := by
  have hx := x.small
  have hy := y.small
  apply overlap_at x.period_pos y.period_pos x.periodic y.periodic (max x.start y.start)
  intro i hi
  rw [x.agrees _ (by omega) (by omega), y.agrees _ (by omega) (by omega)]

theorem Run.distance (r : Run S) {i j : Nat} (hi : i ≤ r.count) (hj : j ≤ r.count)
    (h : j ≤ i + A) : (r.pos j - r.pos i)*4 ≤ m := by
  by_cases hle : i ≤ j
  · exact r.nearby hle hj h
  · have h' := r.mono (i := j) (j := i) (by omega) hi
    omega

/-- Induction on sliding windows. Starts of successive chosen witnesses
need not be monotone. The common extension covers the whole intervening
interval, even when the next chosen start moves to the left. -/
theorem Run.chain (r : Run S) {i : Nat} {x : Witness S} (hi : i < A)
    (hx : x.start = r.pos i) (a : Nat) (ha : a + A ≤ r.count)
    (j : Nat) (y : Witness S) (h1 : a ≤ j) (h2 : j < a + A) (hy : y.start = r.pos j) :
    x.seq = y.seq ∧ ∀ t, x.start ≤ t → t < y.start + m → x.seq t = S.w t := by
  induction a generalizing j y with
  | zero =>
    have e := x.join y
      (by rw [hx, hy]; exact r.distance (by omega) (by omega) (by omega))
      (by rw [hx, hy]; exact r.distance (by omega) (by omega) (by omega))
    refine ⟨e, ?_⟩
    intro t ht ht'
    by_cases h : y.start ≤ t
    · rw [e]; exact y.agrees _ h (by omega)
    · have hd := r.distance (i := i) (j := j) (by omega) (by omega) (by omega)
      exact x.agrees _ ht (by omega)
  | succ a ih =>
    obtain ⟨k,z,hk1,hk2,hz⟩ := r.window a (by omega)
    obtain ⟨e, hrow⟩ := ih (by omega) k z hk1 hk2 hz
    have e' := z.join y
      (by rw [hz, hy]; exact r.distance (by omega) (by omega) (by omega))
      (by rw [hz, hy]; exact r.distance (by omega) (by omega) (by omega))
    refine ⟨e.trans e', ?_⟩
    intro t ht ht'
    by_cases h : y.start ≤ t
    · rw [e, e']; exact y.agrees _ h (by omega)
    · have hd := r.distance (i := k) (j := j) (by omega) (by omega) (by omega)
      exact hrow _ ht (by omega)

/-- A run of at least 2A short paths leaves at most 2A paths uncovered.
The endpoints are visits to marks and have identical absolute extension. -/
theorem Run.compress (r : Run S) (h : 2*A ≤ r.count) :
    ∃ (i j : Nat) (x y : Witness S), i < j ∧ j ≤ r.count ∧ i + (r.count - j) ≤ 2*A ∧
      x.start = r.pos i ∧ y.start = r.pos j ∧ x.start < y.start ∧ x.seq = y.seq ∧
      (∀ t, x.start ≤ t → t < y.start + m → x.seq t = S.w t) := by
  obtain ⟨i,x,_,hi,hx⟩ := r.window 0 (by omega)
  obtain ⟨j,y,hj,hj',hy⟩ := r.window (r.count - A) (by omega)
  obtain ⟨e, hh⟩ := r.chain (i := i) (x := x) (by omega) hx (r.count - A)
    (by omega) j y hj hj' hy
  exact ⟨i,j,x,y,by omega,by omega,by omega,hx,hy,
    by rw [hx,hy]; exact r.strict (by omega) (by omega),e,hh⟩


/-! ## Denominator budget shared by all runs -/

def DistinctOrbits (xs : List (Witness S)) :=
  xs.Pairwise (fun x y => ¬SameOrbit x.seq y.seq)

def Covers (xs ys : List (Witness S)) :=
  ∀ x, x ∈ xs → ∃ y, y ∈ ys ∧ SameOrbit x.seq y.seq

theorem representatives (xs : List (Witness S)) :
    ∃ ys : List (Witness S), DistinctOrbits ys ∧ Covers xs ys ∧
      (∀ y, y ∈ ys → y ∈ xs) := by
  induction xs with
  | nil => exact ⟨[], by simp [DistinctOrbits], by simp [Covers], by simp⟩
  | cons x xs ih =>
    obtain ⟨ys,hd,hc,hsub⟩ := ih
    by_cases h : ∃ y, y ∈ ys ∧ SameOrbit x.seq y.seq
    · refine ⟨ys,hd,?_,fun y hy => List.mem_cons_of_mem _ (hsub y hy)⟩
      intro z hz
      rcases List.mem_cons.mp hz with he | he
      · subst z; exact h
      · exact hc z he
    · refine ⟨x :: ys,List.pairwise_cons.mpr ⟨?_,hd⟩,?_,?_⟩
      · intro y hy he
        exact h ⟨y,hy,he⟩
      · intro z hz
        rcases List.mem_cons.mp hz with he | he
        · subst z; exact ⟨x,by simp,0,0,rfl⟩
        · obtain ⟨y, hy, ho⟩ := hc z he
          exact ⟨y,List.mem_cons_of_mem _ hy,ho⟩
      · intro z hz
        rcases List.mem_cons.mp hz with he | he
        · exact List.mem_cons.mpr (Or.inl he)
        · exact List.mem_cons_of_mem _ (hsub z he)

theorem SameOrbit.transfer (hu : Periodic u p) (hp : 0 < p)
    (hv : Periodic v q) (ho : SameOrbit u v) : Periodic u q := by
  obtain ⟨i,j,e⟩ := ho
  have h : Periodic (shift u i) q := e.symm ▸ hv.shifted j
  have he : shift u q = u := by
    apply overlap_at hp hp (hu.shifted q) hu i
    intro k _
    change u (q + (i + k)) = u (i + k)
    rw [show q + (i + k) = i + (k + q) by omega]
    exact h k
  intro k
  rw [Nat.add_comm]
  exact congrFun he k

private theorem nodup_join {xs ys : List α} (hx : xs.Nodup) (hy : ys.Nodup)
    (h : ∀ z, z ∈ xs → z ∈ ys → False) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hx
    rw [List.cons_append, List.nodup_cons]
    constructor
    · intro hz
      rcases List.mem_append.mp hz with he | he
      · exact hn he
      · exact h x (by simp) he
    · exact ih hd (fun z hz => h z (List.mem_cons_of_mem _ hz))

def spent (xs : List (Witness S)) := xs.flatMap Witness.departures

theorem Witness.departures_nodup (x : Witness S) : x.departures.Nodup := by
  apply nodup_slice
  rw [Nat.zero_add]
  exact x.distinct

theorem spent_nodup {xs : List (Witness S)} (hd : DistinctOrbits xs) :
    (spent xs).Nodup := by
  induction xs with
  | nil => simp [spent]
  | cons x xs ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp hd
    apply nodup_join x.departures_nodup (ih h2)
    intro z hz he
    obtain ⟨y,hy,hy'⟩ := List.mem_flatMap.mp he
    exact x.disjoint y (h1 y hy) z hz hy'

theorem spent_bound {xs : List (Witness S)} (hd : DistinctOrbits xs) :
    (spent xs).length ≤ A := by
  refine Nat.le_trans (distinct_bound (spent_nodup hd) ?_) S.size
  intro z hz
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hz
  obtain ⟨i,_,hi,rfl⟩ := mem_slice.mp hx
  exact x.marked i (by omega)

def periodSum (xs : List (Witness S)) := (xs.map Witness.period).sum

theorem period_cost (xs : List (Witness S)) :
    periodSum xs * (4*A) ≤ (spent xs).length * m := by
  induction xs with
  | nil => simp [periodSum, spent]
  | cons x xs ih =>
    have h : (spent (x :: xs)).length = x.k + (spent xs).length := by
      simp only [spent, List.flatMap_cons, List.length_append, Witness.departures, length_slice]
    rw [h, show periodSum (x :: xs) = x.period + periodSum xs by
      simp [periodSum], Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add x.short ih

/-- Sum of k over the chosen classes is the length of the spent list.
Consequently the sum of the actual periods is at most m/4. -/
theorem period_budget {xs : List (Witness S)} (hd : DistinctOrbits xs) :
    periodSum xs * 4 ≤ m :=
  small_span S.positive (spent_bound hd) (period_cost xs)

def factors (b : Nat) : List (Witness S) → Nat
  | [] => 1
  | x :: xs => (b ^ x.period - 1) * factors b xs

def commonDen (b n : Nat) (xs : List (Witness S)) := b^n * factors b xs

theorem pow_gt_one {b d : Nat} (hb : 2 ≤ b) (hd : 0 < d) : 1 < b ^ d := by
  have h := Nat.pow_le_pow_right (by omega : 0 < b) hd
  simpa using Nat.lt_of_lt_of_le (by simpa using (show 1 < b from hb) : 1 < b^1) h

theorem factors_pos {b : Nat} (hb : 2 ≤ b) (xs : List (Witness S)) :
    0 < factors b xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    have h := pow_gt_one hb x.period_pos
    exact Nat.mul_pos (by omega : 0 < b^x.period - 1) ih

theorem factors_le (b : Nat) (xs : List (Witness S)) : factors b xs ≤ b^(periodSum xs) := by
  induction xs with
  | nil => simp [factors, periodSum]
  | cons x xs ih =>
    rw [factors, show periodSum (x::xs) = x.period + periodSum xs by
      simp [periodSum], Nat.pow_add]
    exact Nat.mul_le_mul (Nat.sub_le _ _) ih

theorem factors_dvd (b : Nat) {x : Witness S} {xs : List (Witness S)} (h : x ∈ xs) :
    b^x.period - 1 ∣ factors b xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [factors]
    rcases List.mem_cons.mp h with he | he
    · subst y; exact Nat.dvd_mul_right _ _
    · obtain ⟨t,ht⟩ := ih he
      exact ⟨(b^y.period - 1)*t, by rw [ht, Nat.mul_left_comm]⟩

theorem block_dvd (b n : Nat) (xs : List (Witness S)) {d : Nat} (hd : d ≤ n) :
    b ^ d ∣ commonDen b n xs := by
  refine ⟨b^(n-d) * factors b xs, ?_⟩
  rw [commonDen, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hd]

theorem phase_dvd (b n : Nat) {xs ys : List (Witness S)} (hc : Covers xs ys)
    {x : Witness S} (hx : x ∈ xs) (i : Nat) :
    ∃ d, 0 < d ∧ Periodic (shift x.seq i) d ∧ b ^ d - 1 ∣ commonDen b n ys := by
  obtain ⟨y,hy,ho⟩ := hc x hx
  have hp := ho.transfer x.periodic x.period_pos y.periodic
  refine ⟨y.period,y.period_pos,hp.shifted i,?_⟩
  obtain ⟨t,ht⟩ := factors_dvd b hy
  exact ⟨b^n*t,by rw [commonDen, ht, Nat.mul_left_comm]⟩

/-- Integer form of the joint height estimate. The exponent bound is
independent of the alphabet size, the number of runs, C and L. -/
theorem denominator_bound {b n : Nat} (hb : 2 ≤ b) (hm : m ≤ n)
    {ys : List (Witness S)} (hd : DistinctOrbits ys) :
    0 < commonDen b n ys ∧ (commonDen b n ys)^4 ≤ b^(5*n) := by
  have hb' : 0 < b := by omega
  refine ⟨Nat.mul_pos (Nat.pow_pos hb') (factors_pos hb ys), ?_⟩
  have h : commonDen b n ys ≤ b^(n + periodSum ys) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left _ (factors_le b ys)
  refine Nat.le_trans (Nat.pow_le_pow_left h 4) ?_
  rw [← Nat.pow_mul]
  have hq := period_budget hd
  exact Nat.pow_le_pow_right hb' (by omega)


/-! ## Exact arithmetic of a periodic segment

The finite block has value digits b w k / b^k. The periodic tail has value
digits b w d / (b^d-1). We clear denominators, so every formula is over ℕ.
-/

def digits (b : Nat) (w : Word Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => digits b w k * b + w k

theorem digits_congr {w w' : Word Nat} {k : Nat} (b : Nat)
    (h : ∀ i, i < k → w i = w' i) : digits b w k = digits b w' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [digits, digits, h k (by omega), ih (fun i hi => h i (by omega))]

theorem digits_bound {b k : Nat} {w : Word Nat} (h : ∀ i, i < k → w i < b) :
    digits b w k < b^k := by
  induction k with
  | zero => simp [digits]
  | succ k ih =>
    have hle := ih (fun i hi => h i (by omega))
    have hm := Nat.mul_le_mul_right b (show digits b w k + 1 ≤ b^k from hle)
    rw [Nat.succ_mul] at hm
    have hk := h k (by omega)
    rw [digits, Nat.pow_succ]
    omega

theorem digits_add (b : Nat) (w : Word Nat) (s k : Nat) :
    digits b w (s+k) = digits b w s * b^k + digits b (shift w s) k := by
  induction k with
  | zero => simp [digits]
  | succ k ih =>
    rw [← Nat.add_assoc, digits, ih, Nat.add_mul, digits, Nat.pow_succ,
        Nat.mul_assoc, Nat.add_assoc]
    rfl

/-- Exact identity for two endpoint tails. In lowest terms their
denominators may be smaller, but the same d works for both phases. -/
theorem periodic_segment {b d : Nat} {w : Word Nat} (hb : 2 ≤ b)
    (hd : 0 < d) (hp : Periodic w d) (k : Nat) :
    digits b w k * (b^d - 1) + digits b (shift w k) d = digits b w d * b^k := by
  have hw : shift w d = w := by
    funext i
    unfold shift
    rw [Nat.add_comm, hp i]
  have e := digits_add b w k d
  rw [Nat.add_comm k d, digits_add b w d k, hw] at e
  have he : b^d = b^d - 1 + 1 := by have h := pow_gt_one hb hd; omega
  rw [he, Nat.mul_succ] at e
  omega

theorem periodic_endpoints {b d : Nat} {w : Word Nat} (hb : 2 ≤ b)
    (hd : 0 < d) (hp : Periodic w d) (s k : Nat) :
    digits b (shift w s) k * (b^d - 1) + digits b (shift w (s+k)) d =
      digits b (shift w s) d * b^k := by
  have h := periodic_segment hb hd (hp.shifted s) k
  rw [show shift (shift w s) k = shift w (s+k) by
    funext i; simp only [shift, Nat.add_assoc]] at h
  exact h

/-- The compressed interval is evaluated in the original word. Both
endpoints come from the actual first and last windows of the run. -/
theorem Run.two_tails {T : System Nat m A} (r : Run T) {b : Nat}
    (hb : 2 ≤ b) (h : 2*A ≤ r.count) :
    ∃ (i j : Nat) (x y : Witness T), i < j ∧ j ≤ r.count ∧ i + (r.count - j) ≤ 2*A ∧
      x.start = r.pos i ∧ y.start = r.pos j ∧ x.start < y.start ∧ x.seq = y.seq ∧
      digits b (shift T.w x.start) (y.start - x.start) * (b^x.period - 1) +
        digits b (shift y.seq y.start) x.period =
        digits b (shift x.seq x.start) x.period * b^(y.start - x.start) := by
  obtain ⟨i,j,x,y,h1,h2,h3,h4,h5,h6,h7,h8⟩ := r.compress h
  refine ⟨i,j,x,y,h1,h2,h3,h4,h5,h6,h7,?_⟩
  have he : digits b (shift T.w x.start) (y.start - x.start) =
      digits b (shift x.seq x.start) (y.start - x.start) :=
    digits_congr b (fun t ht => (h8 (x.start+t) (by omega) (by omega)).symm)
  have h' := periodic_endpoints hb x.period_pos x.periodic x.start (y.start - x.start)
  rw [Nat.add_sub_of_le (Nat.le_of_lt h6)] at h'
  rw [he, ← h7]
  exact h'


end CurveDraft.Words
