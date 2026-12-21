-- VERBATIM COPY of the challenge definitions (lines 1-133 of ComparatorChallenges/LogspaceEquality.lean),
-- used only because the compiled challenge module was not yet available. The `sorry`
-- theorem is omitted. The probes below are identical to those in LogspaceProbe.lean.
import Mathlib

namespace OAI

/-! Exact logarithmic-space derandomization for finite transition-table machines. -/

namespace ExactDerandomization

abbrev Word := List Bool
abbrev Language := Set Word
abbrev CoinTape := ℕ → Bool

inductive Direction where
  | left | stay | right
  deriving DecidableEq

inductive InputSymbol where
  | leftMarker | bit (b : Bool) | rightMarker
  deriving DecidableEq

def Direction.move (d : Direction) (z : ℤ) : ℤ :=
  match d with
  | .left => z - 1
  | .stay => z
  | .right => z + 1

def Direction.moveInput (d : Direction) {n : ℕ} (i : Fin (n + 2)) : Fin (n + 2) :=
  match d with
  | .left => ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  | .stay => i
  | .right => ⟨min (i.val + 1) (n + 1), by omega⟩

def readInput (x : Word) (i : Fin (x.length + 2)) : InputSymbol :=
  if i.val = 0 then .leftMarker else
    match x[i.val - 1]? with
    | some b => .bit b
    | none => .rightMarker

structure Action (q w h : ℕ) where
  nextState : Fin (q + 1)
  write : Fin w → Bool
  workMove : Fin w → Direction
  inputMove : Fin h → Direction

structure Machine (q w h : ℕ) where
  initialState : Fin (q + 1)
  output : Fin (q + 1) → Option Bool
  transition : Fin (q + 1) → (Fin h → InputSymbol) → (Fin w → Bool) → Bool →
    Action q w h

structure Configuration (q w h n : ℕ) where
  state : Fin (q + 1)
  inputPos : Fin h → Fin (n + 2)
  workPos : Fin w → ℤ
  work : Fin w → ℤ → Bool

namespace Machine

variable {q w h : ℕ}

def initial (M : Machine q w h) (n : ℕ) : Configuration q w h n where
  state := M.initialState
  inputPos := fun _ => ⟨0, by omega⟩
  workPos := fun _ => 0
  work := fun _ _ => false

def step (M : Machine q w h) (x : Word) (b : Bool)
    (c : Configuration q w h x.length) : Configuration q w h x.length :=
  match M.output c.state with
  | some _ => c
  | none =>
    let a := M.transition c.state (fun j => readInput x (c.inputPos j))
      (fun k => c.work k (c.workPos k)) b
    { state := a.nextState
      inputPos := fun j => (a.inputMove j).moveInput (c.inputPos j)
      workPos := fun k => (a.workMove k).move (c.workPos k)
      work := fun k => Function.update (c.work k) (c.workPos k) (a.write k) }

def run (M : Machine q w h) (x : Word) (coins : CoinTape) :
    ℕ → Configuration q w h x.length
  | 0 => M.initial x.length
  | t + 1 => M.step x (coins t) (M.run x coins t)

def spaceThrough (M : Machine q w h) (x : Word) (coins : CoinTape) (t : ℕ) : ℕ :=
  ∑ k : Fin w, ((Finset.range (t + 1)).image
    (fun s => (M.run x coins s).workPos k)).card

def LogSpace (M : Machine q w h) : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ (x : Word) (coins : CoinTape) (t : ℕ),
    M.spaceThrough x coins t ≤ c * Nat.clog 2 (x.length + 2)

def Deterministic (M : Machine q w h) : Prop :=
  ∀ s i v, M.transition s i v false = M.transition s i v true

def HaltsBy (M : Machine q w h) (x : Word) (t : ℕ) : Prop :=
  ∀ coins : CoinTape, ∃ b : Bool, M.output (M.run x coins t).state = some b

def Decides (M : Machine q w h) (A : Language) : Prop :=
  ∀ x : Word, ∃ (t : ℕ) (b : Bool),
    (b = true ↔ x ∈ A) ∧ ∀ coins : CoinTape,
      M.output (M.run x coins t).state = some b

def extendCoins {t : ℕ} (bits : Fin t → Bool) : CoinTape :=
  fun s => if hs : s < t then bits ⟨s, hs⟩ else false

def acceptanceProbability (M : Machine q w h) (x : Word) (t : ℕ) : ℚ :=
  ((Finset.univ.filter (fun bits : Fin t → Bool =>
    M.output (M.run x (extendCoins bits) t).state = some true)).card : ℚ) /
    (2 : ℚ) ^ t

end Machine

def polynomialClock (c k n : ℕ) : ℕ := c * (n + 2) ^ k

def L : Set Language :=
  {A | ∃ (q w h : ℕ) (M : Machine q w h),
    M.Deterministic ∧ M.LogSpace ∧ M.Decides A}

def RL : Set Language :=
  {A | ∃ (q w h : ℕ) (M : Machine q w h),
    M.LogSpace ∧ ∃ (c k : ℕ), 0 < c ∧ ∀ x : Word,
      M.HaltsBy x (polynomialClock c k x.length) ∧
      (x ∈ A → (1 / 2 : ℚ) ≤ M.acceptanceProbability x
        (polynomialClock c k x.length)) ∧
      (x ∉ A → M.acceptanceProbability x (polynomialClock c k x.length) = 0)}

def BPL : Set Language :=
  {A | ∃ (q w h : ℕ) (M : Machine q w h),
    M.LogSpace ∧ ∃ (c k : ℕ), 0 < c ∧ ∀ x : Word,
      M.HaltsBy x (polynomialClock c k x.length) ∧
      (x ∈ A → (2 / 3 : ℚ) ≤ M.acceptanceProbability x
        (polynomialClock c k x.length)) ∧
      (x ∉ A → M.acceptanceProbability x (polynomialClock c k x.length) ≤ (1 / 3 : ℚ))}

end ExactDerandomization

end OAI

/-! # R3 probes for `ComparatorChallenges/LogspaceEquality.lean` (statement-fidelity review)

Each probe checks one feature of the machine model or of the class definitions.
No probe uses `sorry`. -/

namespace R3LogspaceProbe

open OAI.ExactDerandomization
open OAI.ExactDerandomization.Machine

/-! ## P1. Halting is absorbing, and the coin tape has no look-ahead. -/

/-- Once an output state is reached the configuration never changes again. -/
theorem run_halted {q w h : ℕ} (M : Machine q w h) (x : Word) (coins : CoinTape) (s : ℕ)
    (b : Bool) (hs : M.output (M.run x coins s).state = some b) (d : ℕ) :
    M.run x coins (s + d) = M.run x coins s := by
  induction d with
  | zero => rfl
  | succ d ih =>
    show M.step x (coins (s + d)) (M.run x coins (s + d)) = _
    rw [ih]
    simp only [Machine.step, hs]

/-- The configuration at time `t` depends only on the coins `0, …, t-1`: the coin of step `s`
is read at step `s` only (one-way, read-once access; no look-ahead). -/
theorem run_congr_coins {q w h : ℕ} (M : Machine q w h) (x : Word) (c c' : CoinTape) (t : ℕ)
    (hcc : ∀ s < t, c s = c' s) : M.run x c t = M.run x c' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show M.step x (c t) (M.run x c t) = M.step x (c' t) (M.run x c' t)
    rw [ih (fun s hs => hcc s (by omega)), hcc t (by omega)]

/-! ## P2. Trivial languages are in `L`. -/

/-- A machine with no tapes that halts immediately with answer `b`. -/
def constMachine (b : Bool) : Machine 0 0 0 where
  initialState := 0
  output := fun _ => some b
  transition := fun s _ _ _ => ⟨s, Fin.elim0, Fin.elim0, Fin.elim0⟩

theorem constMachine_logSpace (b : Bool) : (constMachine b).LogSpace :=
  ⟨1, one_pos, fun x coins t => by simp [Machine.spaceThrough]⟩

theorem empty_mem_L : (∅ : Language) ∈ L :=
  ⟨0, 0, 0, constMachine false, fun _ _ _ => rfl, constMachine_logSpace false,
    fun _ => ⟨0, false, by simp, fun _ => rfl⟩⟩

theorem univ_mem_L : (Set.univ : Language) ∈ L :=
  ⟨0, 0, 0, constMachine true, fun _ _ _ => rfl, constMachine_logSpace true,
    fun _ => ⟨0, true, by simp, fun _ => rfl⟩⟩

/-! ## P3. A language that needs the input: "the first bit is 1" is in `L`, `RL` and `BPL`. -/

def FirstBit : Language := {x | x.head? = some true}

/-- States: 0 start, 1 accept, 2 reject, 3 read. One input head, no work tape.
Step 1 moves the head from the left end-marker onto the first input cell; step 2 reads it. -/
def firstBitMachine : Machine 3 0 1 where
  initialState := 0
  output := fun s => if s = 1 then some true else if s = 2 then some false else none
  transition := fun s inp _ _ =>
    if s = 0 then ⟨3, Fin.elim0, Fin.elim0, fun _ => .right⟩
    else ⟨if inp 0 = .bit true then 1 else 2, Fin.elim0, Fin.elim0, fun _ => .stay⟩

theorem firstBitMachine_output (x : Word) (coins : CoinTape) :
    firstBitMachine.output (firstBitMachine.run x coins 2).state =
      some (decide (x.head? = some true)) := by
  rcases x with _ | ⟨a, x⟩
  · rfl
  · cases a <;> rfl

theorem firstBitMachine_logSpace : firstBitMachine.LogSpace :=
  ⟨1, one_pos, fun x coins t => by simp [Machine.spaceThrough]⟩

theorem firstBit_mem_L : FirstBit ∈ L :=
  ⟨3, 0, 1, firstBitMachine, fun _ _ _ => rfl, firstBitMachine_logSpace,
    fun x => ⟨2, decide (x.head? = some true), by simp [FirstBit],
      fun coins => firstBitMachine_output x coins⟩⟩

theorem firstBitMachine_prob (x : Word) :
    firstBitMachine.acceptanceProbability x 2 = if x.head? = some true then 1 else 0 := by
  unfold Machine.acceptanceProbability
  simp only [firstBitMachine_output]
  by_cases hx : x.head? = some true
  · simp [hx]
    norm_num
  · simp [hx]

theorem polynomialClock_two_zero (n : ℕ) : polynomialClock 2 0 n = 2 := by
  simp [polynomialClock]

theorem firstBit_mem_RL : FirstBit ∈ RL := by
  refine ⟨3, 0, 1, firstBitMachine, firstBitMachine_logSpace, 2, 0, two_pos, fun x => ?_⟩
  rw [polynomialClock_two_zero, firstBitMachine_prob]
  refine ⟨fun coins => ⟨_, firstBitMachine_output x coins⟩, fun hx => ?_, fun hx => ?_⟩
  · simp only [FirstBit, Set.mem_ofPred_eq] at hx; norm_num [hx]
  · simp only [FirstBit, Set.mem_ofPred_eq] at hx; norm_num [hx]

theorem firstBit_mem_BPL : FirstBit ∈ BPL := by
  refine ⟨3, 0, 1, firstBitMachine, firstBitMachine_logSpace, 2, 0, two_pos, fun x => ?_⟩
  rw [polynomialClock_two_zero, firstBitMachine_prob]
  refine ⟨fun coins => ⟨_, firstBitMachine_output x coins⟩, fun hx => ?_, fun hx => ?_⟩
  · simp only [FirstBit, Set.mem_ofPred_eq] at hx; norm_num [hx]
  · simp only [FirstBit, Set.mem_ofPred_eq] at hx; norm_num [hx]

/-! ## P4. The probability is computed over genuinely random coins: a machine that copies
its first coin to the output accepts with probability exactly `1/2`. -/

def coinMachine : Machine 2 0 0 where
  initialState := 0
  output := fun s => if s = 1 then some true else if s = 2 then some false else none
  transition := fun _ _ _ b => ⟨if b then 1 else 2, Fin.elim0, Fin.elim0, Fin.elim0⟩

theorem coinMachine_state (x : Word) (coins : CoinTape) :
    (coinMachine.run x coins 1).state = if coins 0 then 1 else 2 := rfl

theorem coin_card : (Finset.univ.filter (fun bits : Fin 1 → Bool =>
    coinMachine.output (if Machine.extendCoins bits 0 then 1 else 2) = some true)).card = 1 := by
  decide

theorem coinMachine_prob (x : Word) : coinMachine.acceptanceProbability x 1 = 1 / 2 := by
  have hcard : (Finset.univ.filter (fun bits : Fin 1 → Bool =>
      coinMachine.output (coinMachine.run x (Machine.extendCoins bits) 1).state =
        some true)).card = 1 := by
    simp only [coinMachine_state]
    exact coin_card
  unfold Machine.acceptanceProbability
  rw [hcard]
  norm_num

/-- With probability `1/2` on every input, this machine is an `RL` machine for `univ`
(one-sided error), but its acceptance probability `1/2` is neither `≥ 2/3` nor `≤ 1/3`. -/
theorem univ_mem_RL_by_coin : (Set.univ : Language) ∈ RL := by
  refine ⟨2, 0, 0, coinMachine, ⟨1, one_pos, fun x coins t => by simp [Machine.spaceThrough]⟩,
    1, 0, one_pos, fun x => ?_⟩
  have hclock : polynomialClock 1 0 x.length = 1 := by simp [polynomialClock]
  rw [hclock, coinMachine_prob]
  refine ⟨fun coins => ?_, fun _ => by norm_num, fun hx => absurd (Set.mem_univ x) hx⟩
  rw [coinMachine_state]
  cases coins 0
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-! ## P5. The space measure is live: a machine whose work head runs right forever is not
`LogSpace` (visited work cells are counted). -/

def runawayMachine : Machine 0 1 0 where
  initialState := 0
  output := fun _ => none
  transition := fun _ _ _ _ => ⟨0, fun _ => false, fun _ => .right, Fin.elim0⟩

theorem runaway_pos (x : Word) (coins : CoinTape) (s : ℕ) :
    (runawayMachine.run x coins s).workPos 0 = s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have h : (runawayMachine.run x coins (s + 1)).workPos 0 =
        (runawayMachine.run x coins s).workPos 0 + 1 := rfl
    rw [h, ih]
    push_cast
    ring

theorem runaway_space (x : Word) (coins : CoinTape) (t : ℕ) :
    runawayMachine.spaceThrough x coins t = t + 1 := by
  unfold Machine.spaceThrough
  rw [Fin.sum_univ_one]
  simp only [runaway_pos]
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]

theorem runaway_not_logSpace : ¬ runawayMachine.LogSpace := by
  rintro ⟨c, -, hc⟩
  have h := hc [] (fun _ => false) c
  rw [runaway_space] at h
  have h2 : Nat.clog 2 ([] : Word).length.succ.succ = 1 := by
    simpa using Nat.clog_pow 2 1 (by norm_num)
  simp only [List.length_nil] at h h2
  rw [h2] at h
  omega

/-! ## P6. None of the three classes is "all languages": each is countable
(finitely many machines for each `(q, w, h)`), while the set of binary languages is not. -/

def encDir : Direction → Fin 3
  | .left => 0
  | .stay => 1
  | .right => 2

def encSym : InputSymbol → Option (Option Bool)
  | .leftMarker => none
  | .bit b => some (some b)
  | .rightMarker => some none

instance : Finite Direction :=
  Finite.of_injective encDir (by intro a b; cases a <;> cases b <;> decide)

instance : Finite InputSymbol :=
  Finite.of_injective encSym (by intro a b h; cases a <;> cases b <;> simp_all [encSym])

instance (q w h : ℕ) : Finite (Action q w h) :=
  Finite.of_injective
    (fun a : Action q w h => (a.nextState, a.write, a.workMove, a.inputMove))
    (by
      rintro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ hab
      simp only [Prod.mk.injEq] at hab
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hab
      rfl)

instance (q w h : ℕ) : Finite (Machine q w h) :=
  Finite.of_injective
    (fun M : Machine q w h => (M.initialState, M.output, M.transition))
    (by
      rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ hab
      simp only [Prod.mk.injEq] at hab
      obtain ⟨rfl, rfl, rfl⟩ := hab
      rfl)

abbrev AnyMachine := Σ q : ℕ, Σ w : ℕ, Σ h : ℕ, Machine q w h

theorem language_not_countable : ¬ Countable Language := by
  rw [← Cardinal.mk_le_aleph0_iff, not_le]
  show Cardinal.aleph0 < Cardinal.mk (Set (List Bool))
  rw [Cardinal.mk_set, Cardinal.mk_list_eq_aleph0]
  exact Cardinal.cantor _

/-- The language a bounded-error machine with clock `(c, k)` decides at threshold `θ`. -/
def thresholdLanguage (θ : ℚ) (p : AnyMachine × ℕ × ℕ) : Language :=
  {x | θ ≤ p.1.2.2.2.acceptanceProbability x (polynomialClock p.2.1 p.2.2 x.length)}

theorem BPL_countable : BPL.Countable := by
  refine (Set.countable_range (thresholdLanguage (2 / 3))).mono ?_
  rintro A ⟨q, w, h, M, -, c, k, -, hA⟩
  refine ⟨⟨⟨q, w, h, M⟩, c, k⟩, ?_⟩
  ext x
  simp only [thresholdLanguage, Set.mem_ofPred_eq]
  constructor
  · intro hx
    by_contra hxA
    have := (hA x).2.2 hxA
    linarith
  · exact (hA x).2.1

theorem RL_countable : RL.Countable := by
  refine (Set.countable_range (thresholdLanguage (1 / 2))).mono ?_
  rintro A ⟨q, w, h, M, -, c, k, -, hA⟩
  refine ⟨⟨⟨q, w, h, M⟩, c, k⟩, ?_⟩
  ext x
  simp only [thresholdLanguage, Set.mem_ofPred_eq]
  constructor
  · intro hx
    by_contra hxA
    have := (hA x).2.2 hxA
    linarith
  · exact (hA x).2.1

/-- The language a halting deterministic machine decides, read off with the all-`false` coins. -/
def decidedLanguage (p : AnyMachine) : Language :=
  {x | ∃ t, p.2.2.2.output (p.2.2.2.run x (fun _ => false) t).state = some true}

theorem L_countable : L.Countable := by
  refine (Set.countable_range decidedLanguage).mono ?_
  rintro A ⟨q, w, h, M, -, -, hA⟩
  refine ⟨⟨q, w, h, M⟩, ?_⟩
  ext x
  simp only [decidedLanguage, Set.mem_ofPred_eq]
  obtain ⟨t, b, hb, hrun⟩ := hA x
  constructor
  · rintro ⟨t', ht'⟩
    have e1 := run_halted M x (fun _ => false) t b (hrun _) t'
    have e2 := run_halted M x (fun _ => false) t' true ht' t
    rw [Nat.add_comm] at e2
    have : some b = some true := by
      rw [← hrun (fun _ => false), ← ht', ← e1, e2]
    exact hb.mp (Option.some.inj this)
  · intro hx
    exact ⟨t, by rw [hrun]; simp [hb.mpr hx]⟩

theorem not_everything : L ≠ Set.univ ∧ RL ≠ Set.univ ∧ BPL ≠ Set.univ := by
  have key : ∀ S : Set Language, S.Countable → S ≠ Set.univ := by
    intro S hS hSu
    rw [hSu] at hS
    exact language_not_countable (Set.countable_univ_iff.mp hS)
  exact ⟨key _ L_countable, key _ RL_countable, key _ BPL_countable⟩

end R3LogspaceProbe
