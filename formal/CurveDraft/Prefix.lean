import Init

/-!
Sections 19–23 of the research draft. A finite word of length m is the
restriction of a stream to [0,m). The tail is never inspected. Block
complexity is expressed by covers, so the alphabet need not be finite.

The final transfer theorems are conditional. 'Separation' is the numerical
consequence of (1) and 'Coding' is the missing geometric/arithmetic input
for each family of approximants. The elementary digit identities, edit
counts, constants, and limit arguments below do not use either input.
-/

namespace CurveDraft.Prefix

abbrev Word (α : Type) := Nat → α

def block {α : Type} (x : Word α) (i n : Nat) : Fin n → α :=
  fun j => x (i + j.val)

/-- p(x[0:m],n) ≤ k. Repetitions in the cover are harmless. -/
def AtMost {α : Type} (x : Word α) (m n k : Nat) : Prop :=
  ∃ blocks : List (Fin n → α), blocks.length ≤ k ∧
    ∀ i, i + n ≤ m → block x i n ∈ blocks

/-- p(x,n) ≤ k for the entire infinite word. -/
def GlobalAtMost {α : Type} (x : Word α) (n k : Nat) : Prop :=
  ∃ blocks : List (Fin n → α), blocks.length ≤ k ∧
    ∀ i, block x i n ∈ blocks

theorem AtMost.restrict {α : Type} {x : Word α} {m M n k : Nat}
    (h : AtMost x M n k) (hm : m ≤ M) : AtMost x m n k := by
  obtain ⟨bs, hb, hc⟩ := h
  exact ⟨bs, hb, fun i hi => hc i (Nat.le_trans hi hm)⟩

theorem GlobalAtMost.restrict {α : Type} {x : Word α} {n k : Nat}
    (h : GlobalAtMost x n k) (m : Nat) : AtMost x m n k := by
  obtain ⟨bs, hb, hc⟩ := h
  exact ⟨bs, hb, fun i _ => hc i⟩

variable {α : Type} [DecidableEq α]

def hamming (x w : Word α) : Nat → Nat
  | 0 => 0
  | i + 1 => hamming x w i + if x i = w i then 0 else 1

theorem hamming_self (x : Word α) (m : Nat) : hamming x x m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [hamming, ih]

theorem hamming_mono (x w : Word α) {m M : Nat} (h : m ≤ M) :
    hamming x w m ≤ hamming x w M := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [hamming]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem least_of_exists {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ j, P j → n ≤ j := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h' : ∃ m, m < n ∧ P m
    · obtain ⟨m, hmn, hm⟩ := h'
      exact ih m hmn hm
    · refine ⟨n, hn, ?_⟩
      intro j hj
      exact Nat.le_of_not_gt (fun hjn => h' ⟨j, hjn, hj⟩)

def Attained (x : Word α) (m n k r : Nat) : Prop :=
  ∃ w, AtMost w m n k ∧ hamming x w m = r

theorem exists_minimum (x : Word α) (m n k : Nat) (hk : 0 < k) :
    ∃ r, Attained x m n k r ∧ ∀ s, Attained x m n k s → r ≤ s := by
  apply least_of_exists
  let w : Word α := fun _ => x 0
  refine ⟨hamming x w m, w, ?_, rfl⟩
  exact ⟨[fun _ => x 0], hk, fun _ _ => List.mem_cons.mpr (.inl rfl)⟩

/-- The k = 0 convention is immaterial to every limit below. -/
noncomputable def distance (x : Word α) (m n k : Nat) : Nat :=
  if hk : 0 < k then Classical.choose (exists_minimum x m n k hk) else 0

theorem distance_spec (x : Word α) (m n k : Nat) (hk : 0 < k) :
    Attained x m n k (distance x m n k) ∧
    ∀ s, Attained x m n k s → distance x m n k ≤ s := by
  unfold distance
  rw [dite_eq_left hk]
  exact Classical.choose_spec (exists_minimum x m n k hk)

def Escapes (x : Word α) (C L : Nat) : Prop :=
  ∀ R, ∃ N, ∀ n, N ≤ n → R < distance x (L*n) n (C*n)

/-- Uniformity is over the comparison word, not over the fixed constants. -/
theorem escapes_iff {x : Word α} {C L : Nat} (hC : 0 < C) :
    Escapes x C L ↔
      ∀ R, ∃ N, ∀ n, N ≤ n → ∀ w, AtMost w (L*n) n (C*n) →
          R < hamming x w (L*n) := by
  constructor
  · intro h R
    obtain ⟨N, hN⟩ := h R
    refine ⟨N+1, ?_⟩
    intro n hn w hw
    have hs := distance_spec x (L*n) n (C*n) (Nat.mul_pos hC (by omega))
    exact Nat.lt_of_lt_of_le (hN n (by omega)) (hs.2 _ ⟨w, hw, rfl⟩)
  · intro h R
    obtain ⟨N, hN⟩ := h R
    refine ⟨N+1, ?_⟩
    intro n hn
    have hs := distance_spec x (L*n) n (C*n) (Nat.mul_pos hC (by omega))
    obtain ⟨w, hw, he⟩ := hs.1
    rw [← he]
    exact hN n (by omega) w hw

theorem Escapes.longer {x : Word α} {C L M : Nat} (h : Escapes x C L)
    (hC : 0 < C) (hLM : L ≤ M) : Escapes x C M := by
  apply (escapes_iff hC).mpr
  intro R
  obtain ⟨N, hN⟩ := (escapes_iff hC).mp h R
  refine ⟨N, ?_⟩
  intro n hn w hw
  have hlen := Nat.mul_le_mul_right n hLM
  exact Nat.lt_of_lt_of_le (hN n hn w (hw.restrict hlen)) (hamming_mono x w hlen)

/-- This also gives the fixed-L liminf statement by choosing any C with
    A*C^d ≤ L. No varying-window assertion is needed. -/
theorem Escapes.prefix_bound {x : Word α} {C L M : Nat} (h : Escapes x C L)
    (hC : 0 < C) (hLM : L ≤ M) :
    ∃ N, ∀ n, N ≤ n → ¬ AtMost x (M*n) n (C*n) := by
  obtain ⟨N, hN⟩ := (escapes_iff hC).mp (h.longer hC hLM) 0
  refine ⟨N, ?_⟩
  intro n hn hw
  have hlt := hN n hn x hw
  rw [hamming_self] at hlt
  exact Nat.lt_irrefl _ hlt

/-- p(n)/n → ∞, expressed by testing positive integer thresholds. -/
def Superlinear (x : Word α) : Prop :=
  ∀ C, 0 < C → ∃ N, ∀ n, N ≤ n → ¬ GlobalAtMost x n (C*n)

theorem superlinear_of_escapes {x : Word α}
    (h : ∀ C, 0 < C → ∃ L, Escapes x C L) : Superlinear x := by
  intro C hC
  obtain ⟨L, hL⟩ := h C hC
  obtain ⟨N, hN⟩ := hL.prefix_bound hC (Nat.le_refl L)
  exact ⟨N, fun n hn hw => hN n hn (hw.restrict _)⟩

/-! ### Quantitative separation and the passage to large windows -/

/-- A common scale is used for the three logarithmic quantities.
Rounding costs can be absorbed in the additive constants in the inputs. -/
structure Sample where
  rank : Nat
  height : Nat
  units : Nat
  proximity : Nat

/-- Admissible records are indexed by C, L and R. -/
abbrev Family := Nat → Nat → Nat → Sample → Prop

/-- Numerical hypothesis from (1) with ε = 1/q. The constant is uniform
over all records from the fixed family of coefficient patterns. -/
def Separation (F : Family) : Prop :=
  ∀ C L R q, 0 < q → ∃ K, ∀ z, F C L R z →
    q*z.proximity ≤ q*(z.rank*z.height) + z.height + z.units + K

/-- Missing input from the construction of approximants. A comparison
word gives a record with dimension ≤ D, height slope ≤ H and proximity
slope ≥ P*L. The unit-height slope U can depend on C, L and R.
The definition requires no relation between D*H and P*L. -/
def Coding (F : Family) (x : Word α) (C L D H P : Nat) : Prop :=
  ∀ R, ∃ U B N : Nat, ∀ n, N ≤ n → ∀ w, AtMost w (L*n) n (C*n) →
    hamming x w (L*n) ≤ R → ∃ z, F C L R z ∧
      z.rank ≤ D ∧ z.height ≤ H*n + B ∧ z.units ≤ U*n + B ∧
      P*L*n ≤ z.proximity + B

/-- If the leading slope is strictly too large, q = H+U+1 leaves at
least one unit of slope. All additive errors give a constant cap on n. -/
theorem separation_cap {z : Sample} {D H U B K P L n q : Nat}
    (hq : q = H + U + 1) (gap : D*H < P*L)
    (hr : z.rank ≤ D) (hh : z.height ≤ H*n + B) (hu : z.units ≤ U*n + B)
    (hp : P*L*n ≤ z.proximity + B)
    (hs : q*z.proximity ≤ q*(z.rank*z.height) + z.height + z.units + K) :
    n ≤ q*(D*B) + B + B + K + q*B := by
  have slope : (q*(D*H) + (H+U)) + 1 ≤ q*(P*L) := by
    have h := Nat.mul_le_mul_left q (Nat.succ_le_of_lt gap)
    rw [Nat.mul_succ] at h
    omega
  have hlo : (q*(D*H) + (H+U))*n + n ≤ q*(P*L*n) := by
    rw [← Nat.succ_mul, ← Nat.mul_assoc q (P*L) n]
    exact Nat.mul_le_mul_right n slope
  have hhi : q*(P*L*n) ≤
      (q*(D*H) + (H+U))*n + (q*(D*B) + B + B + K + q*B) := by
    calc
      _ ≤ q*(z.proximity+B) := Nat.mul_le_mul_left q hp
      _ = q*z.proximity + q*B := Nat.mul_add _ _ _
      _ ≤ q*(z.rank*z.height) + z.height + z.units + K + q*B :=
        Nat.add_le_add_right hs _
      _ ≤ q*(D*(H*n+B)) + (H*n+B) + (U*n+B) + K + q*B :=
        Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left q
            (Nat.mul_le_mul hr hh)) hh) hu) _) _
      _ = _ := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
        omega
  exact Nat.le_of_add_le_add_left (Nat.le_trans hlo hhi)

theorem escape_of_gap {F : Family} {x : Word α} {C L D H P : Nat}
    (sep : Separation F) (code : Coding F x C L D H P)
    (hC : 0 < C) (gap : D*H < P*L) : Escapes x C L := by
  apply (escapes_iff hC).mpr
  intro R
  obtain ⟨U, B, N, make⟩ := code R
  let q := H + U + 1
  obtain ⟨K, bound⟩ := sep C L R q (Nat.succ_pos _)
  refine ⟨N + (q*(D*B) + B + B + K + q*B) + 1, ?_⟩
  intro n hn w hw
  apply Nat.lt_of_not_ge
  intro hclose
  obtain ⟨z, hz, hr, hh, hu, hp⟩ := make n (by omega) w hw hclose
  have := separation_cap (q := q) rfl gap hr hh hu hp (bound z hz)
  omega

/-- Upper bound for the ordered degree-d products, including padding by 1. -/
theorem monomial_bound {C d : Nat} (hC : 0 < C) :
    (1 + 31*C)^d ≤ 32^d*C^d := by
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

/-- Section 20. An integral A is allowed, hence no ceiling is required.
Logarithms are in units of ω log b. -/
theorem theoremB {F : Family} {x : Word α} {r d H : Nat}
    (sep : Separation F)
    (code : ∀ C L, 0 < C → 2 ≤ L → Coding F x C L (r*(1+31*C)^d) H 1) :
    ∃ A : Nat, 2 ≤ A ∧ ∀ C, 0 < C → Escapes x C (A*C^d) := by
  let A := max 2 (r*32^d*H+1)
  have ha : 2 ≤ A := Nat.le_max_left _ _
  have hg : r*32^d*H < A := Nat.le_max_right _ _
  refine ⟨A, ha, ?_⟩
  intro C hC
  have hc : 0 < C^d := Nat.pow_pos hC
  have hl := Nat.le_trans ha (Nat.le_mul_of_pos_right A hc)
  apply escape_of_gap sep (code C _ hC hl) hC
  rw [Nat.one_mul]
  calc
    _ ≤ r*(32^d*C^d)*H :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (monomial_bound hC))
    _ = r*32^d*H*C^d := by ac_rfl
    _ < A*C^d := Nat.mul_lt_mul_of_pos_right hg hc

/-- Section 21. The scale is log b / 4. -/
theorem theoremC {F : Family} {x : Word α} {d : Nat} (hd : 0 < d)
    (sep : Separation F)
    (code : ∀ C L, 0 < C → 2 ≤ L → Coding F x C L ((1+31*C)^d) (5*d) 4) :
    (∀ C, 0 < C → Escapes x C (2*d*32^d*C^d)) ∧ Superlinear x := by
  have result : ∀ C, 0 < C → Escapes x C (2*d*32^d*C^d) := by
    intro C hC
    have h32 : 0 < 32^d := Nat.pow_pos (by decide)
    have hc : 0 < C^d := Nat.pow_pos hC
    have hl : 2 ≤ 2*d*32^d*C^d :=
      Nat.le_trans (Nat.le_mul_of_pos_right _ hd)
        (Nat.le_trans (Nat.le_mul_of_pos_right _ h32) (Nat.le_mul_of_pos_right _ hc))
    apply escape_of_gap sep (code C _ hC hl) hC
    calc
      _ ≤ (32^d*C^d)*(5*d) := Nat.mul_le_mul_right _ (monomial_bound hC)
      _ = 5*(d*32^d*C^d) := by ac_rfl
      _ < (4*2)*(d*32^d*C^d) :=
        Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos (Nat.mul_pos hd h32) hc)
      _ = 4*(2*d*32^d*C^d) := by ac_rfl
  exact ⟨result, superlinear_of_escapes (fun C hc => ⟨_, result C hc⟩)⟩

/-- Quadratic monomials in 31*C variables plus the single coordinate a. -/
def mixedRank (C : Nat) : Nat := (31*C+2)*(31*C+1)/2 + 1

theorem mixedRank_bound {C : Nat} (hC : 0 < C) : mixedRank C ≤ 600*C^2 := by
  have h : (31*C+2)*(31*C+1) ≤ (33*32)*C^2 := by
    calc
      _ ≤ (33*C)*(32*C) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by rw [Nat.pow_two]; ac_rfl
  have hc : 0 < C^2 := Nat.pow_pos hC
  unfold mixedRank
  omega

/-- Section 23. The scale is log b / 2, giving the slopes 2700 and 3000.
The arithmetic identification of F with the π, τ approximants is external. -/
theorem mixed_example {F : Family} {x : Word α}
    (sep : Separation F)
    (code : ∀ C L, 0 < C → 2 ≤ L → Coding F x C L (mixedRank C) 9 2) :
    ∀ C, 0 < C → Escapes x C (3000*C^2) := by
  intro C hC
  have hc : 0 < C^2 := Nat.pow_pos hC
  apply escape_of_gap sep (code C _ hC (by omega)) hC
  have hr := mixedRank_bound hC
  omega

/-! ### Exact digit and sparse correction arithmetic (section 19) -/

/-- Numerator after multiplication by b^m. -/
def numerator (b : Nat) (d : Word Nat) : Nat → Nat
  | 0 => 0
  | m+1 => numerator b d m * b + d m

theorem numerator_lt {b : Nat} {d : Word Nat} (hd : ∀ i, d i < b) (m : Nat) :
    numerator b d m < b^m := by
  induction m with
  | zero => simp [numerator]
  | succ m ih =>
    rw [numerator, Nat.pow_succ]
    have hm := Nat.mul_le_mul_right b (Nat.succ_le_of_lt ih)
    rw [Nat.succ_mul] at hm
    have := hd m
    omega

theorem numerator_add (b : Nat) (d : Word Nat) (m t : Nat) :
    numerator b d (m+t) =
      numerator b d m * b^t + numerator b (fun i => d (m+i)) t := by
  induction t with
  | zero => simp [numerator]
  | succ t ih =>
    rw [Nat.add_succ, numerator, ih, numerator, Nat.pow_succ, Nat.add_mul,
      Nat.mul_assoc, Nat.add_assoc]

/-- For any finite continuation the truncation error is less than b^(-m),
with both sides multiplied by b^(m+t). -/
theorem tail_bound {b : Nat} {d : Word Nat} (hd : ∀ i, d i < b) (m t : Nat) :
    numerator b d (m+t) - numerator b d m * b^t < b^t := by
  rw [numerator_add, Nat.add_sub_cancel_left]
  exact numerator_lt (fun i => hd (m+i)) t

abbrev Edit := Nat × Int

def edits {b : Nat} (x w : Word (Fin b)) : Nat → List Edit
  | 0 => []
  | m+1 =>
    if x m = w m then edits x w m
    else (m+1, (x m).val - ((w m).val : Int)) :: edits x w m

theorem edits_length {b : Nat} (x w : Word (Fin b)) (m : Nat) :
    (edits x w m).length = hamming x w m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [edits, hamming]
    split <;> simp_all

theorem edits_valid {b : Nat} (x w : Word (Fin b)) (m : Nat) :
    ∀ e ∈ edits x w m, 0 < e.1 ∧ e.1 ≤ m ∧ -(b : Int) < e.2 ∧ e.2 < b := by
  induction m with
  | zero => simp [edits]
  | succ m ih =>
    intro e he
    have hprev (h : e ∈ edits x w m) :
        0 < e.1 ∧ e.1 ≤ m+1 ∧ -(b : Int) < e.2 ∧ e.2 < b := by
      have := ih e h
      omega
    rw [edits] at he
    split at he
    · exact hprev he
    · rcases List.mem_cons.mp he with rfl | h
      · have hx := (x m).isLt
        have hw := (w m).isLt
        dsimp
        omega
      · exact hprev h

/-- Each edit contributes its digit difference times b^(-j), in units
of the common denominator b^m. -/
def editSum (b m : Nat) : List Edit → Int
  | [] => 0
  | e :: es => e.2 * (b : Int)^(m-e.1) + editSum b m es

private theorem editSum_step (b m : Nat) (es : List Edit)
    (h : ∀ e ∈ es, e.1 ≤ m) :
    editSum b (m+1) es = editSum b m es * b := by
  induction es with
  | nil => simp [editSum]
  | cons e es ih =>
    have he := h e (List.mem_cons.mpr (.inl rfl))
    have ht := ih (fun a ha => h a (List.mem_cons.mpr (.inr ha)))
    rw [editSum, editSum, ht, show m+1-e.1 = (m-e.1)+1 by omega,
      Int.pow_succ, Int.add_mul, Int.mul_assoc]

def digits {b : Nat} (x : Word (Fin b)) : Word Nat := fun i => (x i).val

theorem edits_exact {b : Nat} (x w : Word (Fin b)) (m : Nat) :
    (numerator b (digits x) m : Int) - numerator b (digits w) m =
      editSum b m (edits x w m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hs := editSum_step b m (edits x w m) (fun e he => (edits_valid x w m e he).2.1)
    rw [← ih, Int.sub_mul] at hs
    rw [numerator, numerator, Int.natCast_add, Int.natCast_add,
      Int.natCast_mul, Int.natCast_mul, edits]
    split
    · next he => rw [hs]; unfold digits; rw [he]; omega
    · rw [editSum, hs]
      simp only [digits, Nat.sub_self, Int.pow_zero, Int.mul_one]
      omega

/-! ### The Thue–Morse blocks and denominators (sections 22–23) -/

/-- Binary digit parity by stripping the low bit. -/
def tm : Nat → Bool
  | 0 => false
  | n+1 => Bool.xor (tm ((n+1)/2)) (decide ((n+1)%2 = 1))
termination_by n => n
decreasing_by omega

private theorem tm_low (n : Nat) :
    tm n = Bool.xor (tm (n/2)) (decide (n%2 = 1)) := by
  cases n with
  | zero => rw [tm]; rfl
  | succ n => rw [tm]

theorem tm_block (h k j : Nat) (hj : j < 2^k) :
    tm (h * 2^k + j) = Bool.xor (tm h) (tm j) := by
  induction k generalizing j with
  | zero =>
    have hz : j = 0 := by rw [Nat.pow_zero] at hj; omega
    rw [hz, Nat.pow_zero, Nat.mul_one, Nat.add_zero, show tm 0 = false by rw [tm]]
    cases tm h <;> rfl
  | succ k ih =>
    rw [Nat.pow_succ] at hj
    rw [Nat.pow_succ, ← Nat.mul_assoc, tm_low (h * 2^k * 2 + j),
      show (h * 2^k * 2 + j) / 2 = h * 2^k + j/2 by omega,
      show (h * 2^k * 2 + j) % 2 = j%2 by omega,
      ih (j/2) (by omega), tm_low j]
    exact Bool.xor_assoc _ _ _

def bit (j : Nat) : Nat := if tm j then 1 else 0

theorem bit_lt (j : Nat) : bit j < 2 := by
  unfold bit
  split <;> decide

theorem bit_block (h k j : Nat) (hj : j < 2^k) :
    (bit (h*2^k+j) : Int) = (bit h : Int) + (1-2*(bit h : Int))*(bit j : Int) := by
  unfold bit
  rw [tm_block h k j hj]
  cases tm h <;> cases tm j <;> decide

/-- Numerator of a block of length D, or of its binary complement. -/
def phase (D a h : Nat) : Nat := if tm h then 2^D-1-a else a

theorem phase_eq (h k m : Nat) (hm : m ≤ 2^k) :
    numerator 2 (fun i => bit (h*2^k+i)) m = phase m (numerator 2 bit m) h := by
  induction m with
  | zero => simp [numerator, phase]
  | succ m ih =>
    have ha := numerator_lt bit_lt m
    have hd := bit_lt m
    rw [numerator, ih (by omega), numerator]
    have hi : m < 2^k := hm
    have he := bit_block h k m hi
    unfold phase
    rw [Nat.pow_succ]
    cases hx : tm h
    · have hb : bit h = 0 := by simp [bit, hx]
      rw [hb] at he
      simp at he ⊢
      omega
    · have hb : bit h = 1 := by simp [bit, hx]
      rw [hb] at he
      simp at he ⊢
      omega

/-- Horner form of the J-block truncation. Only a depends on the digits
inside the first D positions. -/
def tauBlocks (D a : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => tauBlocks D a h * 2^D + phase D a h

theorem tau_truncation (k J : Nat) :
    numerator 2 bit (J*2^k) = tauBlocks (2^k) (numerator 2 bit (2^k)) J := by
  induction J with
  | zero => simp [numerator, tauBlocks]
  | succ J ih =>
    rw [Nat.succ_mul, numerator_add, ih, phase_eq J k _ (Nat.le_refl _), tauBlocks]

private theorem two_pow_gt (n : Nat) : n < 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

theorem dyadic_window {n : Nat} (hn : 0 < n) :
    ∃ k, n ≤ 2^k ∧ 2^k < 2*n ∧ ∀ j, n ≤ 2^j → k ≤ j := by
  obtain ⟨k, hk, hmin⟩ := least_of_exists (P := fun k => n ≤ 2^k)
    ⟨n, Nat.le_of_lt (two_pow_gt n)⟩
  refine ⟨k, hk, ?_, hmin⟩
  cases k with
  | zero => rw [Nat.pow_zero]; omega
  | succ k =>
    have hp : 2^k < n := Nat.lt_of_not_ge (fun h => Nat.not_succ_le_self k (hmin k h))
    rw [Nat.pow_succ]
    omega

/-- J is the smallest integer with 2^J ≥ b^L. This integer definition
does not require a real logarithm. -/
theorem truncation_length (b L : Nat) :
    ∃ J, b^L ≤ 2^J ∧ ∀ i, b^L ≤ 2^i → J ≤ i :=
  least_of_exists ⟨b^L, Nat.le_of_lt (two_pow_gt _)⟩

theorem tau_precision {b L n J k : Nat} (hJ : b^L ≤ 2^J) (hk : n ≤ 2^k) (t : Nat) :
    b^(L*n) ≤ 2^(J*2^k) ∧
    numerator 2 bit (J*2^k+t) -
      tauBlocks (2^k) (numerator 2 bit (2^k)) J * 2^t < 2^t := by
  constructor
  · rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left hJ n)
      (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hk)
  · rw [← tau_truncation]
    exact tail_bound bit_lt _ _

/-- Integer form of the degree-d word denominator bound. -/
theorem polynomial_denominator {Q b n : Nat} (hQ : Q^4 ≤ b^(5*n)) (d : Nat) :
    (Q^d)^4 ≤ b^(5*d*n) := by
  rw [← Nat.pow_mul, Nat.mul_comm d 4, Nat.pow_mul,
    show 5*d*n = 5*n*d by ac_rfl, Nat.pow_mul]
  exact Nat.pow_le_pow_left hQ d

/-- Squaring the word coordinates and adjoining a denominator dividing
2^D costs at most (9/2)*n*log b. -/
theorem mixed_denominator {Q b n D : Nat} (hb : 2 ≤ b)
    (hQ : Q^4 ≤ b^(5*n)) (hD : D < 2*n) :
    (Q^2 * 2^D)^2 ≤ b^(9*n) := by
  have h : 2^(D*2) ≤ b^(4*n) :=
    Nat.le_trans (Nat.pow_le_pow_left hb _)
      (Nat.pow_le_pow_right (by omega) (by omega))
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
    show 9*n = 5*n + 4*n by omega, Nat.pow_add]
  exact Nat.mul_le_mul hQ h

end CurveDraft.Prefix
