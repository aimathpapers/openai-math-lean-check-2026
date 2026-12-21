import OAI.LinearAlgebra.SpectralBooks.ExactExponent

/-!
# An encoding-independent restatement of OpenAI's `square_exponent`

Written by the checking session (not part of the repository under test).

OpenAI's theorem `OAI.LinearAlgebra.SpectralBooks.square_exponent` states
`formalOmega F 1 1 1 = 9 / 4` for every field `F`. Its statement uses OpenAI's own inductive
encoding of straight-line programs (`Gate`, `Program` with de Bruijn register numbering: the
newest register is index `0`), `MatrixAlgorithm`, `registerPolynomial`, `FormalCorrect`,
`wireDimension`, `FormalAdmissibleExponent` and `formalOmega`.

This file restates the exponent in a deliberately different, Mathlib-only encoding:

* `MyComputes s t`: a list `v : Fin s → MvPolynomial I F` of `s` polynomials, each the sum,
  difference or product of two operands, an operand being a variable `X x`, a constant `C c`
  or an EARLIER entry `v j` (`j < i`); every target `t o` must be a variable, a constant or an
  entry of the list. Variables and constants are free; each `+`, `-`, `*` costs one.
* `target F n`: the `n²` entries `∑ j, X (inl (i, j)) * X (inr (j, k))` of the product of two
  generic `n × n` matrices (`target_eq_matrix_mul` identifies them with Mathlib's `Matrix` product).
* `MyAdmissible F τ`, `myOmega F := sInf {τ | MyAdmissible F τ}`.

Results.

* `bridge_a`: every formally correct `MatrixAlgorithm F n n n` of cost `c` gives `MyComputes c`.
* `bridge_b`: every `MyComputes s` gives a formally correct `MatrixAlgorithm F n n n` of cost
  `≤ s`.
* `myAdmissible_iff : MyAdmissible F τ ↔ FormalAdmissibleExponent F 1 1 1 τ`, hence
  `myOmega_eq : myOmega F = formalOmega F 1 1 1`, hence (using OpenAI's `square_exponent`)
  `myOmega_eq_nine_fourths : myOmega F = 9 / 4`.
* `my_upper`, `my_lower`: the two plain-language halves of `myOmega F = 9 / 4`, stated in the
  independent model with the `sInf` removed.
* Non-vacuity, independent of OpenAI's development: `myComputes_one`, `myComputes_naive`
  (`2 n³` operations for every `n`), `myAdmissible_three`, and the a-priori range
  `myOmega_mem_Icc : myOmega F ∈ Set.Icc 2 3` (the lower end because the `n²` outputs are
  pairwise distinct non-leaf polynomials).
-/

namespace G9MxBridge

noncomputable section

/-! ## The independent model -/

section Model

variable {F I : Type*} [CommRing F]

/-- `v` is a straight-line computation of length `s`: entry `i` is the sum, difference or product
of two operands, each a variable, a constant, or an earlier entry `v j` with `j < i`. -/
def IsComputation {s : ℕ} (v : Fin s → MvPolynomial I F) : Prop :=
  ∀ i : Fin s, ∃ a b : MvPolynomial I F,
    ((∃ x, a = MvPolynomial.X x) ∨ (∃ c, a = MvPolynomial.C c) ∨ ∃ j < i, a = v j) ∧
    ((∃ x, b = MvPolynomial.X x) ∨ (∃ c, b = MvPolynomial.C c) ∨ ∃ j < i, b = v j) ∧
    (v i = a + b ∨ v i = a - b ∨ v i = a * b)

/-- The family `t` is computed with `s` arithmetic operations: some computation of length `s`
has every target among its entries, the variables, or the constants. -/
def MyComputes {ι : Type*} (s : ℕ) (t : ι → MvPolynomial I F) : Prop :=
  ∃ v : Fin s → MvPolynomial I F, IsComputation v ∧
    ∀ o, (∃ x, t o = MvPolynomial.X x) ∨ (∃ c, t o = MvPolynomial.C c) ∨ ∃ j, t o = v j

end Model

/-- The `n²` entries of the product of two generic `n × n` matrices, with the variables of the
left matrix indexed by `Sum.inl (i, j)` and those of the right matrix by `Sum.inr (j, k)`. -/
def target (F : Type*) [CommRing F] (n : ℕ) :
    Fin n × Fin n → MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) F :=
  fun p => ∑ j : Fin n, MvPolynomial.X (Sum.inl (p.1, j)) * MvPolynomial.X (Sum.inr (j, p.2))

/-- `τ` is an admissible exponent: for every `ε > 0` there is `C > 0` such that every `n ≥ 1`
has a computation of the `n × n` product with at most `C · n ^ (τ + ε)` operations. -/
def MyAdmissible (F : Type*) [Field F] (τ : ℝ) : Prop :=
  ∀ ε : ℝ, ε > 0 → ∃ C : ℝ, C > 0 ∧ ∀ n : ℕ, n ≥ 1 →
    ∃ s : ℕ, MyComputes s (target F n) ∧ (s : ℝ) ≤ C * (n : ℝ) ^ (τ + ε)

/-- The matrix multiplication exponent in the independent model. -/
def myOmega (F : Type*) [Field F] : ℝ := sInf {τ : ℝ | MyAdmissible F τ}

/-- The power in `MyAdmissible` is Mathlib's real power `Real.rpow`. -/
example (F : Type*) [Field F] (τ : ℝ) : MyAdmissible F τ ↔
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ s : ℕ, MyComputes s (target F n) ∧ (s : ℝ) ≤ C * Real.rpow (n : ℝ) (τ + ε) :=
  Iff.rfl

open MvPolynomial in
/-- The targets are the entries of Mathlib's matrix product of the two generic matrices. -/
theorem target_eq_matrix_mul (F : Type*) [CommRing F] (n : ℕ) (i k : Fin n) :
    target F n (i, k) =
      ((Matrix.of fun i j => X (Sum.inl (i, j)) :
          Matrix (Fin n) (Fin n) (MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) F)) *
        (Matrix.of fun j k => X (Sum.inr (j, k)) :
          Matrix (Fin n) (Fin n) (MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) F))) i k := by
  simp [target, Matrix.mul_apply]

open MvPolynomial

/-! ## An `ℕ`-indexed working form of the model -/

section Internal

variable {F I : Type*} [CommRing F]

/-- `a` is an operand at position `m` of the `ℕ`-indexed computation `v`. -/
def Op (v : ℕ → MvPolynomial I F) (m : ℕ) (a : MvPolynomial I F) : Prop :=
  (∃ x, a = X x) ∨ (∃ c, a = C c) ∨ ∃ j < m, a = v j

/-- The first `s` entries of `v` form a computation. -/
def Good (v : ℕ → MvPolynomial I F) (s : ℕ) : Prop :=
  ∀ i < s, ∃ a b, Op v i a ∧ Op v i b ∧ (v i = a + b ∨ v i = a - b ∨ v i = a * b)

lemma Op.mono {v : ℕ → MvPolynomial I F} {m m' : ℕ} {a : MvPolynomial I F} (h : m ≤ m')
    (ha : Op v m a) : Op v m' a := by
  rcases ha with ha | ha | ⟨j, hj, rfl⟩
  · exact Or.inl ha
  · exact Or.inr (Or.inl ha)
  · exact Or.inr (Or.inr ⟨j, by omega, rfl⟩)

lemma Op.congr {v v' : ℕ → MvPolynomial I F} {m : ℕ} {a : MvPolynomial I F}
    (hv : ∀ j < m, v' j = v j) (ha : Op v m a) : Op v' m a := by
  rcases ha with ha | ha | ⟨j, hj, rfl⟩
  · exact Or.inl ha
  · exact Or.inr (Or.inl ha)
  · exact Or.inr (Or.inr ⟨j, hj, (hv j hj).symm⟩)

lemma Good.congr {v v' : ℕ → MvPolynomial I F} {s : ℕ} (hv : ∀ j < s, v' j = v j)
    (h : Good v s) : Good v' s := by
  intro i hi
  obtain ⟨a, b, ha, hb, hab⟩ := h i hi
  have hv' : ∀ j < i, v' j = v j := fun j hj => hv j (by omega)
  refine ⟨a, b, ha.congr hv', hb.congr hv', ?_⟩
  rw [hv i hi]
  exact hab

/-- Appending one operation to a computation. -/
lemma Good.append {v : ℕ → MvPolynomial I F} {s : ℕ} (h : Good v s) {a b w : MvPolynomial I F}
    (ha : Op v s a) (hb : Op v s b) (hw : w = a + b ∨ w = a - b ∨ w = a * b) :
    ∃ v' : ℕ → MvPolynomial I F, Good v' (s + 1) ∧ (∀ c, Op v s c → Op v' (s + 1) c) ∧
      Op v' (s + 1) w := by
  let v' : ℕ → MvPolynomial I F := fun m => if m = s then w else v m
  have hagree : ∀ j < s, v' j = v j := fun j hj => by simp [v', hj.ne]
  have hs : v' s = w := by simp [v']
  refine ⟨v', ?_, fun c hc => (hc.congr hagree).mono (Nat.le_succ s),
    Or.inr (Or.inr ⟨s, Nat.lt_succ_self s, hs.symm⟩)⟩
  intro i hi
  by_cases his : i < s
  · exact (h.congr hagree) i his
  · obtain rfl : i = s := by omega
    exact ⟨a, b, ha.congr hagree, hb.congr hagree, by rw [hs]; exact hw⟩

/-- The `Fin`-indexed model and the `ℕ`-indexed working form agree. -/
lemma myComputes_iff {ι : Type*} {s : ℕ} {t : ι → MvPolynomial I F} :
    MyComputes s t ↔ ∃ v : ℕ → MvPolynomial I F, Good v s ∧ ∀ o, Op v s (t o) := by
  constructor
  · rintro ⟨vf, hvf, ht⟩
    let v : ℕ → MvPolynomial I F := fun m => if h : m < s then vf ⟨m, h⟩ else 0
    have hv : ∀ j : Fin s, v j = vf j := fun j => by simp [v, j.isLt]
    refine ⟨v, fun i hi => ?_, fun o => ?_⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := hvf ⟨i, hi⟩
      have conv : ∀ c : MvPolynomial I F, ((∃ x, c = X x) ∨ (∃ c', c = C c') ∨
          ∃ j < (⟨i, hi⟩ : Fin s), c = vf j) → Op v i c := by
        rintro c (h | h | ⟨j, hj, rfl⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨j, Fin.lt_def.mp hj, (hv j).symm⟩)
      refine ⟨a, b, conv a ha, conv b hb, ?_⟩
      rw [hv ⟨i, hi⟩]
      exact hab
    · rcases ht o with h | h | ⟨j, hj⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨j, j.isLt, by rw [hj, hv]⟩)
  · rintro ⟨v, hv, ht⟩
    refine ⟨fun i => v i, fun i => ?_, fun o => ?_⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := hv i i.isLt
      have conv : ∀ c : MvPolynomial I F, Op v i c →
          ((∃ x, c = X x) ∨ (∃ c', c = C c') ∨ ∃ j < i, c = v j) := by
        rintro c (h | h | ⟨j, hj, rfl⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨⟨j, by omega⟩, Fin.lt_def.mpr hj, rfl⟩)
      exact ⟨a, b, conv a ha, conv b hb, hab⟩
    · rcases ht o with h | h | ⟨j, hj, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨⟨j, hj⟩, h⟩)

end Internal

/-! ## Bridge (a): OpenAI programs give computations in the independent model -/

section BridgeA

open OAI.MatrixMultiplication.Arithmetic (Gate Program)
open OAI.LinearAlgebra.SpectralBooks (registerPolynomial)

variable {F I : Type*} [CommRing F]

omit [CommRing F] in
lemma cost_step {r : ℕ} (p : Program F I r) (g : Gate F I (Fin r)) :
    (p.step g).cost = p.cost + g.cost := rfl

private lemma step_new {r : ℕ} {p : Program F I r} {v : ℕ → MvPolynomial I F}
    (hv : Good v p.cost) (hk : ∀ k, Op v p.cost (registerPolynomial p k))
    {w : MvPolynomial I F} (hw : ∃ a b, Op v p.cost a ∧ Op v p.cost b ∧
      (w = a + b ∨ w = a - b ∨ w = a * b)) :
    ∃ v' : ℕ → MvPolynomial I F, Good v' (p.cost + 1) ∧
      ∀ k : Fin (r + 1), Op v' (p.cost + 1) (Fin.cases w (registerPolynomial p) k) := by
  obtain ⟨a, b, ha, hb, hab⟩ := hw
  obtain ⟨v', hv', hmono, hnew⟩ := hv.append ha hb hab
  refine ⟨v', hv', fun k => ?_⟩
  refine Fin.cases ?_ (fun k => ?_) k
  · exact hnew
  · exact hmono _ (hk k)

/-- Every OpenAI program of cost `c` is simulated by a computation of length `c` in which every
register polynomial is an operand. Induction on `Program`; the de Bruijn numbering is handled by
`Fin.cases` exactly as in `registerPolynomial`. -/
theorem exists_good_of_program {r : ℕ} (p : Program F I r) :
    ∃ v : ℕ → MvPolynomial I F, Good v p.cost ∧ ∀ k, Op v p.cost (registerPolynomial p k) := by
  induction p with
  | nil => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _), fun k => k.elim0⟩
  | @step r p g ih =>
    obtain ⟨v, hv, hk⟩ := ih
    cases g with
    | constant c =>
      refine ⟨v, hv, fun k => ?_⟩
      refine Fin.cases ?_ (fun k => ?_) k
      · exact Or.inr (Or.inl ⟨c, rfl⟩)
      · exact hk k
    | input x =>
      refine ⟨v, hv, fun k => ?_⟩
      refine Fin.cases ?_ (fun k => ?_) k
      · exact Or.inl ⟨x, rfl⟩
      · exact hk k
    | add i j => exact step_new hv hk ⟨_, _, hk i, hk j, Or.inl rfl⟩
    | sub i j => exact step_new hv hk ⟨_, _, hk i, hk j, Or.inr (Or.inl rfl)⟩
    | mul i j => exact step_new hv hk ⟨_, _, hk i, hk j, Or.inr (Or.inr rfl)⟩

end BridgeA

/-! ## Bridge (b): computations in the independent model give OpenAI programs -/

section BridgeB

open OAI.MatrixMultiplication.Arithmetic (Gate Program)
open OAI.LinearAlgebra.SpectralBooks (registerPolynomial)

variable {F I : Type*} [CommRing F]

/-- The polynomial `q` sits in some register of the program `p`. -/
def Avail {r : ℕ} (p : Program F I r) (q : MvPolynomial I F) : Prop :=
  ∃ k, registerPolynomial p k = q

lemma Avail.step {r : ℕ} {p : Program F I r} {q : MvPolynomial I F} (g : Gate F I (Fin r))
    (h : Avail p q) : Avail (p.step g) q := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k.succ, hk⟩

/-- Variables and constants can be loaded into a register at cost `0`. -/
lemma add_operand {r : ℕ} (p : Program F I r) (a : MvPolynomial I F)
    (ha : (∃ x, a = X x) ∨ (∃ c, a = C c) ∨ Avail p a) :
    ∃ (r' : ℕ) (p' : Program F I r'), p'.cost = p.cost ∧ (∀ q, Avail p q → Avail p' q) ∧
      Avail p' a := by
  rcases ha with ⟨x, rfl⟩ | ⟨c, rfl⟩ | ha
  · exact ⟨_, p.step (.input x), rfl, fun q hq => hq.step _, ⟨0, rfl⟩⟩
  · exact ⟨_, p.step (.constant c), rfl, fun q hq => hq.step _, ⟨0, rfl⟩⟩
  · exact ⟨_, p, rfl, fun q hq => hq, ha⟩

/-- One operation of the independent model costs one gate. -/
lemma add_binary {r : ℕ} (p : Program F I r) {a b w : MvPolynomial I F}
    (ha : (∃ x, a = X x) ∨ (∃ c, a = C c) ∨ Avail p a)
    (hb : (∃ x, b = X x) ∨ (∃ c, b = C c) ∨ Avail p b)
    (hw : w = a + b ∨ w = a - b ∨ w = a * b) :
    ∃ (r' : ℕ) (p' : Program F I r'), p'.cost = p.cost + 1 ∧
      (∀ q, Avail p q → Avail p' q) ∧ Avail p' w := by
  obtain ⟨r1, p1, hc1, hm1, ka, hka⟩ := add_operand p a ha
  have hb1 : (∃ x, b = X x) ∨ (∃ c, b = C c) ∨ Avail p1 b := by
    rcases hb with hb | hb | hb
    exacts [Or.inl hb, Or.inr (Or.inl hb), Or.inr (Or.inr (hm1 _ hb))]
  obtain ⟨r2, p2, hc2, hm2, kb, hkb⟩ := add_operand p1 b hb1
  obtain ⟨ka', hka'⟩ := hm2 a ⟨ka, hka⟩
  have hmono : ∀ (g : Gate F I (Fin r2)) q, Avail p q → Avail (p2.step g) q :=
    fun g q hq => (hm2 q (hm1 q hq)).step g
  have hcost : ∀ g : Gate F I (Fin r2), g.cost = 1 → (p2.step g).cost = p.cost + 1 := by
    intro g hg
    rw [cost_step, hg, hc2, hc1]
  rcases hw with rfl | rfl | rfl
  · refine ⟨_, p2.step (.add ka' kb), hcost _ rfl, hmono _, ⟨0, ?_⟩⟩
    show registerPolynomial p2 ka' + registerPolynomial p2 kb = a + b
    rw [hka', hkb]
  · refine ⟨_, p2.step (.sub ka' kb), hcost _ rfl, hmono _, ⟨0, ?_⟩⟩
    show registerPolynomial p2 ka' - registerPolynomial p2 kb = a - b
    rw [hka', hkb]
  · refine ⟨_, p2.step (.mul ka' kb), hcost _ rfl, hmono _, ⟨0, ?_⟩⟩
    show registerPolynomial p2 ka' * registerPolynomial p2 kb = a * b
    rw [hka', hkb]

/-- The first `m` entries of a computation are produced by a program of cost `≤ m`. -/
lemma build_prefix {v : ℕ → MvPolynomial I F} {s : ℕ} (hv : Good v s) :
    ∀ m ≤ s, ∃ (r : ℕ) (p : Program F I r), p.cost ≤ m ∧ ∀ j < m, Avail p (v j) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨0, .nil, le_refl _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm
    obtain ⟨r, p, hc, hp⟩ := ih (by omega)
    obtain ⟨a, b, ha, hb, hab⟩ := hv m (by omega)
    have conv : ∀ c, Op v m c → (∃ x, c = X x) ∨ (∃ c', c = C c') ∨ Avail p c := by
      rintro c (h | h | ⟨j, hj, rfl⟩)
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (hp j hj))]
    obtain ⟨r', p', hc', hm', hw⟩ := add_binary p (conv a ha) (conv b hb) hab
    refine ⟨r', p', by omega, fun j hj => ?_⟩
    by_cases hjm : j < m
    · exact hm' _ (hp j hjm)
    · obtain rfl : j = m := by omega
      exact hw

/-- Outputs that are variables or constants are loaded at cost `0`. -/
lemma add_outputs {ι : Type*} {r : ℕ} (p : Program F I r) (t : ι → MvPolynomial I F)
    (ht : ∀ o, (∃ x, t o = X x) ∨ (∃ c, t o = C c) ∨ Avail p (t o)) (S : Finset ι) :
    ∃ (r' : ℕ) (p' : Program F I r'), p'.cost = p.cost ∧ (∀ q, Avail p q → Avail p' q) ∧
      ∀ o ∈ S, Avail p' (t o) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨r, p, rfl, fun q hq => hq, by simp⟩
  | insert o S ho ih =>
    obtain ⟨r1, p1, hc1, hm1, hS⟩ := ih
    have h1 : (∃ x, t o = X x) ∨ (∃ c, t o = C c) ∨ Avail p1 (t o) := by
      rcases ht o with h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (hm1 _ h))]
    obtain ⟨r2, p2, hc2, hm2, ho2⟩ := add_operand p1 (t o) h1
    refine ⟨r2, p2, hc2.trans hc1, fun q hq => hm2 q (hm1 q hq), fun o' ho' => ?_⟩
    rcases Finset.mem_insert.mp ho' with rfl | ho'
    · exact ho2
    · exact hm2 _ (hS o' ho')

/-- A computation of length `s` of a finite family gives an OpenAI program of cost `≤ s` with an
output register for every target. -/
theorem exists_program_of_good {ι : Type*} [Fintype ι] {v : ℕ → MvPolynomial I F} {s : ℕ}
    (hv : Good v s) {t : ι → MvPolynomial I F} (ht : ∀ o, Op v s (t o)) :
    ∃ (r : ℕ) (p : Program F I r) (out : ι → Fin r), p.cost ≤ s ∧
      ∀ o, registerPolynomial p (out o) = t o := by
  obtain ⟨r, p, hc, hp⟩ := build_prefix hv s le_rfl
  have ht' : ∀ o, (∃ x, t o = X x) ∨ (∃ c, t o = C c) ∨ Avail p (t o) := by
    intro o
    rcases ht o with h | h | ⟨j, hj, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (h ▸ hp j hj))
  obtain ⟨r', p', hc', -, hS⟩ := add_outputs p t ht' Finset.univ
  choose out hout using fun o => hS o (Finset.mem_univ o)
  exact ⟨r', p', out, hc' ▸ hc, hout⟩

end BridgeB

/-! ## The bridge for the matrix product, and equality of the exponents -/

section Matrix

open OAI.MatrixMultiplication.Arithmetic (MatrixAlgorithm)
open OAI.LinearAlgebra.SpectralBooks (FormalCorrect FormalAdmissibleExponent formalOmega
  wireDimension)

variable {F : Type*} [Field F]

/-- (b) A computation in the independent model gives a formally correct OpenAI algorithm of no
larger cost. -/
theorem bridge_b {n s : ℕ} (h : MyComputes s (target F n)) :
    ∃ P : MatrixAlgorithm F n n n, FormalCorrect P ∧ P.cost ≤ s := by
  obtain ⟨v, hv, ht⟩ := myComputes_iff.mp h
  obtain ⟨r, p, out, hc, hout⟩ := exists_program_of_good hv ht
  exact ⟨⟨r, p, fun i k => out (i, k)⟩, fun i k => hout (i, k), hc⟩

/-- (a) A formally correct OpenAI algorithm gives a computation of the same cost in the
independent model. -/
theorem bridge_a {n : ℕ} (P : MatrixAlgorithm F n n n) (hP : FormalCorrect P) :
    MyComputes P.cost (target F n) := by
  obtain ⟨v, hv, hk⟩ := exists_good_of_program P.program
  refine myComputes_iff.mpr ⟨v, hv, fun o => ?_⟩
  have h := hk (P.output o.1 o.2)
  rw [hP] at h
  exact h

lemma wireDimension_one' (N : ℕ) : wireDimension N 1 = N := by simp [wireDimension]

/-- The two notions of admissible exponent coincide. -/
theorem myAdmissible_iff (F : Type*) [Field F] (τ : ℝ) :
    MyAdmissible F τ ↔ FormalAdmissibleExponent F 1 1 1 τ := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC, hN⟩ := h ε hε
    refine ⟨C, hC, fun N hN1 => ?_⟩
    rw [wireDimension_one']
    obtain ⟨s, hs, hsC⟩ := hN N hN1
    obtain ⟨P, hP, hPs⟩ := bridge_b hs
    exact ⟨P, hP, le_trans (by exact_mod_cast hPs) hsC⟩
  · intro h ε hε
    obtain ⟨C, hC, hN⟩ := h ε hε
    refine ⟨C, hC, fun N hN1 => ?_⟩
    have hP := hN N hN1
    rw [wireDimension_one'] at hP
    obtain ⟨P, hP, hPC⟩ := hP
    exact ⟨P.cost, bridge_a P hP, hPC⟩

/-- The two exponents are equal. -/
theorem myOmega_eq (F : Type*) [Field F] : myOmega F = formalOmega F 1 1 1 := by
  unfold myOmega formalOmega
  congr 1
  ext τ
  exact myAdmissible_iff F τ

end Matrix

/-! ## Unpacking `myOmega F = 9 / 4` -/

/-- Admissible exponents of the independent model are upward closed. -/
lemma MyAdmissible.mono {F : Type*} [Field F] {τ τ' : ℝ} (h : τ ≤ τ') (hτ : MyAdmissible F τ) :
    MyAdmissible F τ' := by
  intro ε hε
  obtain ⟨C, hC, hN⟩ := hτ ε hε
  refine ⟨C, hC, fun n hn => ?_⟩
  obtain ⟨s, hs, hsC⟩ := hN n hn
  refine ⟨s, hs, hsC.trans ?_⟩
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) hC.le

lemma upper_of_eq (F : Type*) [Field F] (hω : myOmega F = 9 / 4) :
    ∀ τ : ℝ, τ > 9 / 4 → MyAdmissible F τ := by
  intro τ hτ
  unfold myOmega at hω
  have hne : {τ : ℝ | MyAdmissible F τ}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Real.sInf_empty] at hω
    norm_num at hω
  obtain ⟨s, hs, hlt⟩ := exists_lt_of_csInf_lt hne (by rw [hω]; exact hτ)
  exact hs.mono hlt.le

lemma not_admissible_of_eq (F : Type*) [Field F] (hω : myOmega F = 9 / 4) {τ : ℝ}
    (hτ : τ < 9 / 4) : ¬ MyAdmissible F τ := by
  intro h
  unfold myOmega at hω
  by_cases hb : BddBelow {τ : ℝ | MyAdmissible F τ}
  · have := csInf_le hb h
    linarith
  · rw [Real.sInf_of_not_bddBelow hb] at hω
    norm_num at hω

lemma lower_of_eq (F : Type*) [Field F] (hω : myOmega F = 9 / 4) :
    ∀ τ : ℝ, τ < 9 / 4 → ∃ ε : ℝ, ε > 0 ∧ ∀ C : ℝ, C > 0 → ∃ n : ℕ, n ≥ 1 ∧
      ∀ s : ℕ, MyComputes s (target F n) → C * (n : ℝ) ^ (τ + ε) < s := by
  intro τ hτ
  have h := not_admissible_of_eq F hω hτ
  unfold MyAdmissible at h
  push Not at h
  obtain ⟨ε, hε, hC⟩ := h
  refine ⟨ε, hε, fun C hCpos => ?_⟩
  obtain ⟨n, hn, hs⟩ := hC C hCpos
  exact ⟨n, hn, fun s hs' => hs s hs'⟩

/-! ## Non-vacuity, independent of OpenAI's development -/

/-- `1 × 1` multiplication with one operation. -/
theorem myComputes_one (F : Type*) [Field F] : MyComputes 1 (target F 1) := by
  refine ⟨fun _ => X (Sum.inl (0, 0)) * X (Sum.inr (0, 0)),
    fun _ => ⟨_, _, Or.inl ⟨_, rfl⟩, Or.inl ⟨_, rfl⟩, Or.inr (Or.inr rfl)⟩,
    fun o => Or.inr (Or.inr ⟨0, ?_⟩)⟩
  obtain ⟨i, k⟩ := o
  fin_cases i; fin_cases k
  simp [target]

section Naive

variable {F I : Type*} [CommRing F]

/-- A sum of `m` products of variables costs `2 m` operations. -/
lemma Good.sum_products {v : ℕ → MvPolynomial I F} {s : ℕ} (hv : Good v s) :
    ∀ (m : ℕ) (f : Fin m → I × I), ∃ v' : ℕ → MvPolynomial I F, Good v' (s + 2 * m) ∧
      (∀ c, Op v s c → Op v' (s + 2 * m) c) ∧
      Op v' (s + 2 * m) (∑ j, X (f j).1 * X (f j).2) := by
  intro m
  induction m with
  | zero =>
    intro f
    refine ⟨v, by simpa using hv, fun c hc => by simpa using hc, Or.inr (Or.inl ⟨0, by simp⟩)⟩
  | succ m ih =>
    intro f
    obtain ⟨v1, hv1, hm1, hS⟩ := ih (fun j => f j.castSucc)
    obtain ⟨v2, hv2, hm2, hP⟩ := hv1.append (a := X (f (Fin.last m)).1)
      (b := X (f (Fin.last m)).2) (Or.inl ⟨_, rfl⟩) (Or.inl ⟨_, rfl⟩) (Or.inr (Or.inr rfl))
    obtain ⟨v3, hv3, hm3, hT⟩ := hv2.append (hm2 _ hS) hP (Or.inl rfl)
    have he : s + 2 * (m + 1) = s + 2 * m + 1 + 1 := by ring
    rw [he, Fin.sum_univ_castSucc]
    exact ⟨v3, hv3, fun c hc => hm3 _ (hm2 _ (hm1 _ hc)), hT⟩

lemma Good.sum_products_family {ι : Type*} {v : ℕ → MvPolynomial I F} {s : ℕ} (hv : Good v s)
    {m : ℕ} (g : ι → Fin m → I × I) (S : Finset ι) :
    ∃ v' : ℕ → MvPolynomial I F, Good v' (s + 2 * m * S.card) ∧
      ∀ o ∈ S, Op v' (s + 2 * m * S.card) (∑ j, X (g o j).1 * X (g o j).2) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨v, by simpa using hv, by simp⟩
  | insert o S ho ih =>
    obtain ⟨v1, hv1, hS⟩ := ih
    obtain ⟨v2, hv2, hm2, hT⟩ := hv1.sum_products m (g o)
    have he : s + 2 * m * (insert o S).card = s + 2 * m * S.card + 2 * m := by
      rw [Finset.card_insert_of_notMem ho]; ring
    rw [he]
    refine ⟨v2, hv2, fun o' ho' => ?_⟩
    rcases Finset.mem_insert.mp ho' with rfl | ho'
    · exact hT
    · exact hm2 _ (hS o' ho')

end Naive

/-- The schoolbook algorithm: `2 n³` operations for every `n`. -/
theorem myComputes_naive (F : Type*) [Field F] (n : ℕ) :
    MyComputes (2 * n ^ 3) (target F n) := by
  have h0 : Good (0 : ℕ → MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) F) 0 :=
    fun i hi => absurd hi (Nat.not_lt_zero _)
  obtain ⟨v, hv, ht⟩ := h0.sum_products_family
    (fun (p : Fin n × Fin n) (j : Fin n) =>
      ((Sum.inl (p.1, j) : (Fin n × Fin n) ⊕ (Fin n × Fin n)), Sum.inr (j, p.2)))
    Finset.univ
  have he : 0 + 2 * n * (Finset.univ : Finset (Fin n × Fin n)).card = 2 * n ^ 3 := by
    simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
  rw [he] at hv ht
  exact myComputes_iff.mpr ⟨v, hv, fun o => ht o (Finset.mem_univ o)⟩

theorem myAdmissible_three (F : Type*) [Field F] : MyAdmissible F 3 := by
  intro ε hε
  refine ⟨2, by norm_num, fun n hn => ⟨2 * n ^ 3, myComputes_naive F n, ?_⟩⟩
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (n : ℝ) ^ (3 : ℕ) = (n : ℝ) ^ (3 : ℝ) := by
    rw [← Real.rpow_natCast]; norm_num
  push_cast
  rw [h3]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
    (by norm_num)

section Range

variable {F : Type*} [Field F]

open Filter Topology

lemma eval_target {n : ℕ} (e : (Fin n × Fin n) ⊕ (Fin n × Fin n) → F) (o : Fin n × Fin n) :
    eval e (target F n o) = ∑ j, e (Sum.inl (o.1, j)) * e (Sum.inr (j, o.2)) := by
  simp [target]

/-- Evaluating entry `o` at the indicator of `{inl (i, 0), inr (0, k)}` detects `o = (i, k)`. -/
lemma eval_target_ind {m : ℕ} (i k : Fin (m + 1)) (o : Fin (m + 1) × Fin (m + 1)) :
    eval (fun y => if y = Sum.inl (i, 0) ∨ y = Sum.inr (0, k) then (1 : F) else 0)
      (target F (m + 1) o) = if o = (i, k) then 1 else 0 := by
  rw [eval_target, Finset.sum_eq_single (0 : Fin (m + 1))]
  · obtain ⟨i', k'⟩ := o
    by_cases hi : i' = i <;> by_cases hk : k' = k <;> simp [hi, hk]
  · intro j _ hj
    simp [hj]
  · simp

lemma target_ne_C {m : ℕ} (o : Fin (m + 1) × Fin (m + 1)) (c : F) :
    target F (m + 1) o ≠ C c := by
  intro h
  have h1 := eval_target_ind (F := F) o.1 o.2 o
  have h0 := eval_target (F := F)
    (0 : (Fin (m + 1) × Fin (m + 1)) ⊕ (Fin (m + 1) × Fin (m + 1)) → F) o
  rw [h, eval_C] at h1 h0
  simp at h0 h1
  rw [h0] at h1
  exact zero_ne_one h1

lemma target_ne_X {m : ℕ} (o : Fin (m + 1) × Fin (m + 1)) (x) : target F (m + 1) o ≠ X x := by
  intro h
  have h1 := eval_target (F := F) (fun y => if y = x then 1 else 0) o
  rw [h, eval_X] at h1
  simp only [ite_true] at h1
  have hz : ∑ j, (if Sum.inl (o.1, j) = x then (1 : F) else 0) *
      (if Sum.inr (j, o.2) = x then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases ha : Sum.inl (o.1, j) = x
    · subst ha; simp
    · simp [ha]
  rw [hz] at h1
  exact one_ne_zero h1

lemma target_injective (m : ℕ) : Function.Injective (target F (m + 1)) := by
  intro o o' h
  have h1 := eval_target_ind (F := F) o.1 o.2 o
  have h2 := eval_target_ind (F := F) o.1 o.2 o'
  rw [← h, h1] at h2
  by_contra hne
  have hne' : ¬ o' = (o.1, o.2) := fun h' => hne h'.symm
  simp [hne'] at h2

/-- Every one of the `n²` pairwise distinct, non-leaf entries needs its own operation. -/
lemma sq_le_of_myComputes {n s : ℕ} (hn : 1 ≤ n) (h : MyComputes s (target F n)) :
    n ^ 2 ≤ s := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨v, -, ht⟩ := h
  have hj : ∀ o, ∃ j, target F (m + 1) o = v j := by
    intro o
    rcases ht o with ⟨x, hx⟩ | ⟨c, hc⟩ | hj
    · exact absurd hx (target_ne_X o x)
    · exact absurd hc (target_ne_C o c)
    · exact hj
  choose f hf using hj
  have hinj : Function.Injective f := by
    intro o o' hoo
    apply target_injective (F := F) m
    rw [hf, hf, hoo]
  have := Fintype.card_le_of_injective f hinj
  simpa [Fintype.card_prod, Fintype.card_fin, sq] using this

lemma MyAdmissible.two_le {τ : ℝ} (h : MyAdmissible F τ) : 2 ≤ τ := by
  by_contra hτ
  push Not at hτ
  set δ : ℝ := (2 - τ) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  obtain ⟨C, hC, hN⟩ := h δ hδpos
  have hev : ∀ᶠ n : ℕ in atTop, C < (n : ℝ) ^ δ ∧ 1 ≤ n :=
    (((tendsto_rpow_atTop hδpos).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop C).and
      (eventually_ge_atTop 1)
  obtain ⟨n, hnC, hn⟩ := hev.exists
  obtain ⟨s, hs, hsC⟩ := hN n hn
  have hsq := sq_le_of_myComputes hn hs
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsplit : (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ δ * (n : ℝ) ^ (τ + δ) := by
    rw [← Real.rpow_add hnpos, ← Real.rpow_natCast]
    congr 1
    rw [hδ]; push_cast; ring
  have hlt : C * (n : ℝ) ^ (τ + δ) < (n : ℝ) ^ (2 : ℕ) := by
    rw [hsplit]
    exact mul_lt_mul_of_pos_right hnC (Real.rpow_pos_of_pos hnpos _)
  have : ((n ^ 2 : ℕ) : ℝ) ≤ s := by exact_mod_cast hsq
  push_cast at this
  linarith

/-- Independently of OpenAI's development: `2 ≤ myOmega F ≤ 3`. -/
theorem myOmega_mem_Icc (F : Type*) [Field F] : myOmega F ∈ Set.Icc (2 : ℝ) 3 := by
  have hne : {τ : ℝ | MyAdmissible F τ}.Nonempty := ⟨3, myAdmissible_three F⟩
  have hbdd : BddBelow {τ : ℝ | MyAdmissible F τ} := ⟨2, fun τ h => h.two_le⟩
  exact ⟨le_csInf hne (fun τ h => h.two_le), csInf_le hbdd (myAdmissible_three F)⟩

end Range

/-! ## The value `9 / 4`, from OpenAI's `square_exponent` -/

-- BEGIN-OAI-VALUE
/-- OpenAI's theorem, restated in the independent model. -/
theorem myOmega_eq_nine_fourths (F : Type*) [Field F] : myOmega F = 9 / 4 :=
  (myOmega_eq F).trans (OAI.LinearAlgebra.SpectralBooks.square_exponent F)

/-- Upper half: every `τ > 9/4` is admissible in the independent model. -/
theorem my_upper (F : Type*) [Field F] : ∀ τ : ℝ, τ > 9 / 4 → MyAdmissible F τ :=
  upper_of_eq F (myOmega_eq_nine_fourths F)

/-- Lower half: for `τ < 9/4` there is `ε > 0` such that for every `C > 0` some `n ≥ 1` has
NO computation of the `n × n` product with at most `C · n ^ (τ + ε)` operations. -/
theorem my_lower (F : Type*) [Field F] :
    ∀ τ : ℝ, τ < 9 / 4 → ∃ ε : ℝ, ε > 0 ∧ ∀ C : ℝ, C > 0 → ∃ n : ℕ, n ≥ 1 ∧
      ∀ s : ℕ, MyComputes s (target F n) → C * (n : ℝ) ^ (τ + ε) < s :=
  lower_of_eq F (myOmega_eq_nine_fourths F)
-- END-OAI-VALUE

end

end G9MxBridge

/-! ### Axiom pins -/

-- BEGIN-OAI-PINS
/-- info: 'G9MxBridge.myOmega_eq_nine_fourths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9MxBridge.myOmega_eq_nine_fourths

/-- info: 'G9MxBridge.my_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9MxBridge.my_lower

/-- info: 'G9MxBridge.my_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9MxBridge.my_upper
-- END-OAI-PINS

/-- info: 'G9MxBridge.myAdmissible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9MxBridge.myAdmissible_iff

/-- info: 'G9MxBridge.myOmega_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9MxBridge.myOmega_eq

/-- info: 'G9MxBridge.myOmega_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9MxBridge.myOmega_mem_Icc
