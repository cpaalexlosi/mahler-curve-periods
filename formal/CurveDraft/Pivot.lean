import Init

/-!
The pivot argument in §§07–08. A term is a pair of a coordinate and an
exponent. Lists enumerate finite sets. The matrix is indexed by the *original*
coordinates, so its definition does not depend on the order used in the proof.
-/

namespace CurveDraft.Pivot

variable {A B J E W K F : Type}

/-- Maximal element of the nonempty part of a list satisfying a predicate.
Only transitivity and irreflexivity are needed, even when there are ties. -/
theorem finite_max (R : A → A → Prop)
    (irr : ∀ a, ¬ R a a) (tr : ∀ {a b c}, R a b → R b c → R a c)
    (P : A → Prop) (xs : List A) (hne : ∃ x ∈ xs, P x) :
    ∃ p ∈ xs, P p ∧ ∀ x ∈ xs, P x → ¬ R p x := by
  induction xs with
  | nil =>
    obtain ⟨x, hx, _⟩ := hne
    cases hx
  | cons y ys ih =>
    by_cases tail : ∃ x ∈ ys, P x
    · obtain ⟨p, hp, pp, hmax⟩ := ih tail
      by_cases better : P y ∧ R p y
      · refine ⟨y, List.mem_cons_self, better.1, ?_⟩
        intro x hx px hx'
        rcases List.mem_cons.mp hx with h | h
        · subst x
          exact irr y hx'
        · exact hmax x h px (tr better.2 hx')
      · refine ⟨p, List.mem_cons_of_mem _ hp, pp, ?_⟩
        intro x hx px hx'
        rcases List.mem_cons.mp hx with h | h
        · subst x
          exact better ⟨px, hx'⟩
        · exact hmax x h px hx'
    · obtain ⟨p, hp, pp⟩ := hne
      rcases List.mem_cons.mp hp with h | h
      · subst p
        refine ⟨y, List.mem_cons_self, pp, ?_⟩
        intro x hx px hx'
        rcases List.mem_cons.mp hx with h | h
        · subst x
          exact irr y hx'
        · exact tail ⟨x, h, px⟩
      · exact False.elim (tail ⟨p, h, pp⟩)

section Sums

variable [OfNat F 0] [Add F]

def total : List A → (A → F) → F
  | [], _ => 0
  | a :: xs, f => f a + total xs f

theorem total_zero (zero_add : ∀ u : F, 0 + u = u)
    (xs : List A) (f : A → F) (hz : ∀ x ∈ xs, f x = 0) :
    total xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total, hz x List.mem_cons_self, zero_add]
    exact ih (fun y hy => hz y (List.mem_cons_of_mem _ hy))

theorem total_single (zero_add : ∀ u : F, 0 + u = u) (add_zero : ∀ u : F, u + 0 = u)
    (xs : List A) (nd : xs.Nodup) (f : A → F) (p : A) (hp : p ∈ xs)
    (hz : ∀ x ∈ xs, x ≠ p → f x = 0) :
    total xs f = f p := by
  induction xs with
  | nil => cases hp
  | cons x xs ih =>
    obtain ⟨fresh, nd'⟩ := List.nodup_cons.mp nd
    by_cases e : x = p
    · subst p
      have aux : ∀ y ∈ xs, f y = 0 := by
        intro y hy
        apply hz y (List.mem_cons_of_mem _ hy)
        intro h
        subst y
        exact fresh hy
      rw [total, total_zero zero_add xs f aux, add_zero]
    · have hp' := (List.mem_cons.mp hp).resolve_left (Ne.symm e)
      rw [total, hz x List.mem_cons_self e, zero_add]
      exact ih nd' hp' (fun y hy => hz y (List.mem_cons_of_mem _ hy))

variable [OfNat F 1] [Mul F]

/-- Scalar facts used to rule out a nontrivial linear relation. -/
structure Scalars (F : Type) [OfNat F 0] [OfNat F 1] [Add F] [Mul F] : Prop where
  zero_add : ∀ u : F, 0 + u = u
  add_zero : ∀ u : F, u + 0 = u
  zero_mul : ∀ u : F, 0 * u = 0
  mul_zero : ∀ u : F, u * 0 = 0
  nonzero_mul : ∀ {u v : F}, u ≠ 0 → v ≠ 0 → u * v ≠ 0
  one_ne_zero : (1 : F) ≠ 0

/-- Combining the coefficients using the independent family γ preserves
the union of supports. The index i ranges over the list I. -/
theorem support_union [OfNat K 0] (s : Scalars F) (I : List A)
    (ι : K → F) (hι : ι 0 = 0) (γ : A → F)
    (indep : ∀ u : A → K, total I (fun i => γ i * ι (u i)) = 0 →
      ∀ i ∈ I, u i = 0)
    (d : A → B → K) (x : B) :
    total I (fun i => γ i * ι (d i x)) ≠ 0 ↔ ∃ i ∈ I, d i x ≠ 0 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hnone
    apply h
    apply total_zero s.zero_add
    intro i hi
    have hd : d i x = 0 :=
      Classical.byContradiction (fun hn => hnone ⟨i, hi, hn⟩)
    rw [hd, hι, s.mul_zero]
  · rintro ⟨i, hi, hd⟩ h
    exact hd (indep (fun j => d j x) h i hi)

/-- Independence of row vectors via vanishing of a relation at every column. -/
def Independent (cols : List A) (M : A → A → F) : Prop :=
  ∀ u : A → F, (∀ c ∈ cols, total cols (fun r => u r * M r c) = 0) →
    ∀ r ∈ cols, u r = 0

/-- Evaluate a putative relation at a maximal row in its support. -/
theorem triangular_independent (s : Scalars F) (cols : List A) (nd : cols.Nodup)
    (M : A → A → F) (R : A → A → Prop)
    (irr : ∀ a, ¬ R a a) (tr : ∀ {a b c}, R a b → R b c → R a c)
    (diag : ∀ r, M r r ≠ 0) (lower : ∀ r c, c ≠ r → M r c ≠ 0 → R c r) :
    Independent cols M := by
  intro u rel r hr
  apply Classical.byContradiction
  intro hn
  obtain ⟨p, hp, up, maximal⟩ :=
    finite_max R irr tr (fun x => u x ≠ 0) cols ⟨r, hr, hn⟩
  have off : ∀ x ∈ cols, x ≠ p → u x * M x p = 0 := by
    intro x hx ne
    by_cases hu : u x = 0
    · rw [hu, s.zero_mul]
    · have hm : M x p = 0 :=
        Classical.byContradiction (fun h => maximal x hx hu (lower x p (Ne.symm ne) h))
      rw [hm, s.mul_zero]
  have single := total_single s.zero_add s.add_zero cols nd
    (fun x => u x * M x p) p hp off
  exact s.nonzero_mul up (diag p) (single.symm.trans (rel p hp))

end Sums

/-- Abstract strict total order, e.g. lexicographic order on ℤ^f. -/
structure Strict (E : Type) where
  lt : E → E → Prop
  irr : ∀ a, ¬ lt a a
  tr : ∀ {a b c}, lt a b → lt b c → lt a c
  apart : ∀ {a b}, a ≠ b → lt a b ∨ lt b a

def priority (mag : Strict W) (lex : Strict E) (weight : J × E → W)
    (x y : J × E) : Prop :=
  mag.lt (weight x) (weight y) ∨ (weight x = weight y ∧ lex.lt x.2 y.2)

theorem priority_irr (mag : Strict W) (lex : Strict E) (weight : J × E → W)
    (x : J × E) : ¬ priority mag lex weight x x := by
  rintro (h | ⟨_, h⟩)
  · exact mag.irr _ h
  · exact lex.irr _ h

theorem priority_tr (mag : Strict W) (lex : Strict E) (weight : J × E → W)
    {x y z : J × E} (h : priority mag lex weight x y)
    (k : priority mag lex weight y z) : priority mag lex weight x z := by
  rcases h with h | ⟨e, h⟩ <;> rcases k with k | ⟨d, k⟩
  · exact Or.inl (mag.tr h k)
  · exact Or.inl (d ▸ h)
  · exact Or.inl (e.symm ▸ k)
  · exact Or.inr ⟨e.trans d, lex.tr h k⟩

/-- For a fixed coordinate the weight and tie-break together separate
all exponents, including those having equal absolute value. -/
def columnOrder (mag : Strict W) (lex : Strict E) (weight : J × E → W) (j : J) :
    Strict E where
  lt a b := priority mag lex weight (j, a) (j, b)
  irr a := priority_irr mag lex weight (j, a)
  tr := fun h k => priority_tr mag lex weight h k
  apart := by
    intro a b ne
    by_cases e : weight (j, a) = weight (j, b)
    · rcases lex.apart ne with h | h
      · exact Or.inl (Or.inr ⟨e, h⟩)
      · exact Or.inr (Or.inr ⟨e.symm, h⟩)
    · rcases mag.apart e with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)

/-- A pivot needs to dominate other supported exponents only in its own
coordinate. -/
def Leading [OfNat F 0] (β : J × E → F) (p : J × E) (o : Strict E) : Prop :=
  β p ≠ 0 ∧ ∀ a, β (p.1, a) ≠ 0 → a ≠ p.2 → o.lt a p.2

theorem exists_pivot [OfNat F 0] (β : J × E → F) (supp : List (J × E))
    (cover : ∀ x, β x ≠ 0 → x ∈ supp) (nz : ∃ x, β x ≠ 0)
    (mag : Strict W) (lex : Strict E) (weight : J × E → W) :
    ∃ p ∈ supp, (∀ x, β x ≠ 0 → ¬ mag.lt (weight p) (weight x)) ∧
      Leading β p (columnOrder mag lex weight p.1) := by
  obtain ⟨x, hx⟩ := nz
  obtain ⟨p, hp, bp, maximal⟩ :=
    finite_max (priority mag lex weight) (priority_irr mag lex weight)
      (priority_tr mag lex weight) (fun y => β y ≠ 0) supp ⟨x, cover x hx, hx⟩
  refine ⟨p, hp, ?_, bp, ?_⟩
  · intro y hy h
    exact maximal y (cover _ hy) hy (Or.inl h)
  · intro a ha ne
    rcases (columnOrder mag lex weight p.1).apart ne with h | h
    · exact h
    · exact False.elim (maximal (p.1, a) (cover _ ha) ha h)

section Translations

variable [Add E] [Sub E]

/-- Properties of translation and its inverse on the exponent lattice. -/
structure Shifts (E : Type) [Add E] [Sub E] : Prop where
  comm : ∀ a b : E, a + b = b + a
  sub_add : ∀ a b : E, a - b + b = a
  add_sub : ∀ a b : E, a + b - b = a

def Invariant (o : Strict E) : Prop :=
  ∀ h a b : E, o.lt a b → o.lt (h + a) (h + b)

omit [Sub E] in
/-- Translation multiplies the weight by a common positive factor.
This only uses that the resulting map is strictly increasing. -/
theorem column_invariant (mag : Strict W) (lex : Strict E) (weight : J × E → W)
    (j : J) (linv : Invariant lex)
    (scale : E → W → W)
    (mono : ∀ h x y, mag.lt x y → mag.lt (scale h x) (scale h y))
    (shift : ∀ h a, weight (j, h + a) = scale h (weight (j, a))) :
    Invariant (columnOrder mag lex weight j) := by
  intro h a b ab
  change priority mag lex weight (j, h + a) (j, h + b)
  unfold priority
  rw [shift, shift]
  rcases ab with smaller | ⟨eq, smaller⟩
  · exact Or.inl (mono h _ _ smaller)
  · exact Or.inr ⟨congrArg (scale h) eq, linv h _ _ smaller⟩

/-- If the row at h also uses the pivot column at h', then h' precedes h
whenever the corresponding exponent a is strictly below the pivot a₀. -/
theorem shift_earlier (d : Shifts E) (o : Strict E) (inv : Invariant o)
    {h h' a a₀ : E} (eq : h' + a₀ = h + a) (lt : o.lt a a₀) : o.lt h' h := by
  have hlt := inv h a a₀ lt
  rw [← eq, d.comm h' a₀, d.comm h a₀] at hlt
  by_cases same : h' = h
  · subst h'
    exact False.elim (o.irr _ hlt)
  rcases o.apart same with earlier | later
  · exact earlier
  · exact False.elim (o.irr _ (o.tr hlt (inv a₀ h h' later)))

def move (h : E) (x : J × E) : J × E := (x.1, h + x.2)

theorem move_injective (d : Shifts E) (p : J × E) {h k : E}
    (e : move h p = move k p) : h = k := by
  have t : h + p.2 - p.2 = k + p.2 - p.2 :=
    congrArg (fun x : J × E => x.2 - p.2) e
  rw [d.add_sub, d.add_sub] at t
  exact t

variable [DecidableEq J] [DecidableEq E] [OfNat F 0] [OfNat F 1]

/-- H is the small box. Rows indexed by move h p for h ∈ H are translates
of β, and all other rows are unchanged. -/
def matrix (H : List E) (β : J × E → F) (p r c : J × E) : F :=
  if r.1 = p.1 ∧ r.2 - p.2 ∈ H then
    β (c.1, c.2 - (r.2 - p.2))
  else if c = r then 1 else 0

theorem translated_entry (d : Shifts E) (H : List E) (β : J × E → F)
    (p : J × E) {h : E} (hh : h ∈ H) (c : J × E) :
    matrix H β p (move h p) c = β (c.1, c.2 - h) := by
  unfold matrix
  change (if p.1 = p.1 ∧ h + p.2 - p.2 ∈ H then
    β (c.1, c.2 - (h + p.2 - p.2)) else _) = _
  rw [d.add_sub, ite_eq_left ⟨rfl, hh⟩]

theorem translated_diagonal (d : Shifts E) (H : List E) (β : J × E → F)
    (p : J × E) {h : E} (hh : h ∈ H) (x : J × E) :
    matrix H β p (move h p) (move h x) = β x := by
  rw [translated_entry d H β p hh]
  change β (x.1, h + x.2 - h) = β x
  rw [d.comm h x.2, d.add_sub]

theorem translated_minor (d : Shifts E) (o : Strict E) (inv : Invariant o)
    (H : List E) (β : J × E → F) (p : J × E) (lead : Leading β p o)
    {h h' : E} (hh : h ∈ H) (ne : h' ≠ h)
    (nz : matrix H β p (move h p) (move h' p) ≠ 0) : o.lt h' h := by
  rw [translated_entry d H β p hh] at nz
  let a := h' + p.2 - h
  have eq : h' + p.2 = h + a := by rw [d.comm h a, d.sub_add]
  have diff : a ≠ p.2 := by
    intro e
    rw [e] at eq
    exact ne (move_injective d p (Prod.ext rfl eq))
  exact shift_earlier d o inv eq (lead.2 a nz diff)

/-- Every non-pivot coordinate precedes the pivot coordinate. Among pivot
coordinates compare exponents. This also handles unreplaced columns. -/
def earlier (p : J × E) (o : Strict E) (c r : J × E) : Prop :=
  r.1 = p.1 ∧ (c.1 = p.1 → o.lt c.2 r.2)

theorem matrix_lower (d : Shifts E) (o : Strict E) (inv : Invariant o)
    (H : List E) (β : J × E → F) (p : J × E) (lead : Leading β p o)
    (r c : J × E) (ne : c ≠ r) (nz : matrix H β p r c ≠ 0) :
    earlier p o c r := by
  unfold matrix at nz
  by_cases rep : r.1 = p.1 ∧ r.2 - p.2 ∈ H
  · rw [ite_eq_left rep] at nz
    refine ⟨rep.1, ?_⟩
    intro same
    rw [same] at nz
    let h := r.2 - p.2
    let a := c.2 - h
    have hc : h + a = c.2 := by rw [d.comm h a, d.sub_add]
    have hr : h + p.2 = r.2 := d.sub_add _ _
    have diff : a ≠ p.2 := by
      intro e
      rw [e] at hc
      exact ne (Prod.ext (same.trans rep.1.symm) (hc.symm.trans hr))
    have lt := inv h a p.2 (lead.2 a nz diff)
    rw [hc, hr] at lt
    exact lt
  · rw [ite_eq_right rep, ite_eq_right ne] at nz
    exact False.elim (nz rfl)

variable [Add F] [Mul F]

/-- Independence of *all* rows of the square matrix, for any list of distinct
columns. The finite box containment enters only when evaluating the forms. -/
theorem translated_independent (s : Scalars F) (d : Shifts E)
    (o : Strict E) (inv : Invariant o)
    (cols : List (J × E)) (nd : cols.Nodup)
    (H : List E) (β : J × E → F) (p : J × E) (lead : Leading β p o) :
    Independent cols (matrix H β p) := by
  apply triangular_independent s cols nd (matrix H β p) (earlier p o)
  · intro r h
    exact o.irr _ (h.2 h.1)
  · intro a b c ab bc
    exact ⟨bc.1, fun same => o.tr (ab.2 same) (bc.2 ab.1)⟩
  · intro r
    by_cases rep : r.1 = p.1 ∧ r.2 - p.2 ∈ H
    · have eq : move (r.2 - p.2) p = r := Prod.ext rep.1.symm (d.sub_add _ _)
      have diag := translated_diagonal d H β p rep.2 p
      rw [eq] at diag
      rw [diag]
      exact lead.1
    · unfold matrix
      rw [ite_eq_right rep, ite_eq_left rfl]
      exact s.one_ne_zero
  · exact matrix_lower d o inv H β p lead

end Translations

section Eval

variable [OfNat F 0] [OfNat F 1] [Add F] [Mul F]

/-- The extra scalar identities for evaluating the translated forms. -/
structure EvalLaws (F : Type) [OfNat F 0] [OfNat F 1] [Add F] [Mul F] : Prop
    extends Scalars F where
  add_comm : ∀ a b : F, a + b = b + a
  add_assoc : ∀ a b c : F, a + b + c = a + (b + c)
  mul_comm : ∀ a b : F, a * b = b * a
  mul_assoc : ∀ a b c : F, a * b * c = a * (b * c)
  mul_add : ∀ a b c : F, a * (b + c) = a * b + a * c

omit [OfNat F 1] [Mul F] in
theorem total_congr (xs : List A) {f g : A → F} (e : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total, total, e x List.mem_cons_self, ih (fun y hy => e y (List.mem_cons_of_mem _ hy))]

theorem total_add (s : EvalLaws F) (xs : List A) (f g : A → F) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => exact (s.zero_add _).symm
  | cons x xs ih =>
    rw [total, ih, total, total,
        s.add_assoc (f x) (g x), ← s.add_assoc (g x), s.add_comm (g x) (total xs f),
        s.add_assoc (total xs f), s.add_assoc (f x) (total xs f)]

theorem total_swap (s : EvalLaws F) (xs : List A) (ys : List B) (f : A → B → F) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    apply Eq.symm
    exact total_zero s.zero_add ys _ (fun _ _ => rfl)
  | cons x xs ih =>
    simp only [total, ih, total_add s]

theorem total_mul (s : EvalLaws F) (xs : List A) (u : F) (f : A → F) :
    total xs (fun x => u * f x) = u * total xs f := by
  induction xs with
  | nil => exact (s.mul_zero _).symm
  | cons x xs ih => rw [total, ih, total, s.mul_add]

/-- A change of index may enlarge the ambient set if the additional
summands are all zero. -/
theorem total_reindex [DecidableEq B] (s : EvalLaws F)
    (xs : List A) (ys : List B) (nx : xs.Nodup) (ny : ys.Nodup)
    (g : A → B) (inj : ∀ x z, g x = g z → x = z)
    (inside : ∀ x ∈ xs, g x ∈ ys) (f : B → F)
    (cover : ∀ y ∈ ys, f y ≠ 0 → ∃ x ∈ xs, g x = y) :
    total ys f = total xs (fun x => f (g x)) := by
  let a := fun x y => if g x = y then f y else 0
  calc
    _ = total ys (fun y => total xs (fun x => a x y)) := by
      apply total_congr
      intro y hy
      by_cases hz : f y = 0
      · rw [hz]
        exact (total_zero s.zero_add xs _ (fun x _ => by simp [a, hz])).symm
      obtain ⟨x, hx, eq⟩ := cover y hy hz
      have off : ∀ z ∈ xs, z ≠ x → a z y = 0 := by
        intro z _ ne
        exact ite_eq_right (fun e => ne (inj z x (e.trans eq.symm)))
      rw [total_single s.zero_add s.add_zero xs nx (fun z => a z y) x hx off]
      exact (ite_eq_left eq).symm
    _ = total xs (fun x => total ys (a x)) := (total_swap s xs ys a).symm
    _ = _ := by
      apply total_congr
      intro x hx
      have off : ∀ y ∈ ys, y ≠ g x → a x y = 0 :=
        fun _ _ ne => ite_eq_right (Ne.symm ne)
      rw [total_single s.zero_add s.add_zero ys ny (a x) (g x) (inside x hx) off]
      exact ite_eq_left rfl

variable [Add E] [Sub E] [DecidableEq J] [DecidableEq E]

def monomial (X : J → F) (z : E → F) (x : J × E) : F := X x.1 * z x.2

/-- In the large box each replaced row takes exactly the value z^h Q.
Only the actual support of β has to fit after translation. -/
theorem translated_eval (s : EvalLaws F) (d : Shifts E)
    (H : List E) (β : J × E → F) (p : J × E) {h : E} (hh : h ∈ H)
    (supp cols : List (J × E)) (ns : supp.Nodup) (nc : cols.Nodup)
    (cover : ∀ x, β x ≠ 0 → x ∈ supp)
    (inside : ∀ x ∈ supp, move h x ∈ cols)
    (X : J → F) (z : E → F) (power : ∀ a b, z (a + b) = z a * z b) :
    total cols (fun c => matrix H β p (move h p) c * monomial X z c) =
      z h * total supp (fun x => β x * monomial X z x) := by
  have inj : ∀ x y : J × E, move h x = move h y → x = y := by
    intro x y eq
    have e : h + x.2 - h = h + y.2 - h := congrArg (fun t => t.2 - h) eq
    rw [d.comm h x.2, d.comm h y.2, d.add_sub, d.add_sub] at e
    have fst := congrArg Prod.fst eq
    exact Prod.ext fst e
  let f := fun c => matrix H β p (move h p) c * monomial X z c
  have range : ∀ c ∈ cols, f c ≠ 0 → ∃ x ∈ supp, move h x = c := by
    intro c _ hn
    refine ⟨(c.1, c.2 - h), cover _ ?_, Prod.ext rfl ?_⟩
    · intro hz
      apply hn
      unfold f
      rw [translated_entry d H β p hh, hz, s.zero_mul]
    · change h + (c.2 - h) = c.2
      rw [d.comm, d.sub_add]
  rw [total_reindex s supp cols ns nc (move h) inj inside f range, ← total_mul s]
  apply total_congr
  intro x _
  unfold f
  rw [translated_diagonal d H β p hh]
  change β x * (X x.1 * z (h + x.2)) = z h * (β x * (X x.1 * z x.2))
  rw [power, ← s.mul_assoc (X x.1), s.mul_comm (X x.1) (z h),
      s.mul_assoc (z h) (X x.1), ← s.mul_assoc (β x), s.mul_comm (β x) (z h),
      s.mul_assoc (z h) (β x)]

/-- Finite part of the construction. A single supported maximum supplies
independent forms, with a distinct replaced row for each small-box shift
and the claimed value at the monomial vector. -/
theorem exists_translated_system (s : EvalLaws F) (d : Shifts E)
    (H : List E) (β : J × E → F) (supp cols : List (J × E))
    (ns : supp.Nodup) (nc : cols.Nodup)
    (cover : ∀ x, β x ≠ 0 → x ∈ supp) (nz : ∃ x, β x ≠ 0)
    (inside : ∀ h ∈ H, ∀ x ∈ supp, move h x ∈ cols)
    (mag : Strict W) (lex : Strict E) (linv : Invariant lex)
    (weight : J × E → W) (scale : E → W → W)
    (mono : ∀ h x y, mag.lt x y → mag.lt (scale h x) (scale h y))
    (shift : ∀ j h a, weight (j, h + a) = scale h (weight (j, a)))
    (X : J → F) (z : E → F) (power : ∀ a b, z (a + b) = z a * z b) :
    ∃ p ∈ supp, β p ≠ 0 ∧
      (∀ x, β x ≠ 0 → ¬ mag.lt (weight p) (weight x)) ∧
      Independent cols (matrix H β p) ∧
      (∀ h k, move h p = move k p → h = k) ∧
      ∀ h ∈ H, move h p ∈ cols ∧
        matrix H β p (move h p) (move h p) = β p ∧
        total cols (fun c => matrix H β p (move h p) c * monomial X z c) =
          z h * total supp (fun x => β x * monomial X z x) := by
  obtain ⟨p, hp, maximum, lead⟩ := exists_pivot β supp cover nz mag lex weight
  have inv := column_invariant mag lex weight p.1 linv scale mono (shift p.1)
  refine ⟨p, hp, lead.1, maximum, ?_, fun _ _ => move_injective d p, ?_⟩
  · exact translated_independent s.toScalars d _ inv cols nc H β p lead
  · intro h hh
    exact ⟨inside h hh p hp, translated_diagonal d H β p hh p,
      translated_eval s d H β p hh supp cols ns nc cover (inside h hh) X z power⟩

end Eval

end CurveDraft.Pivot
