import Mathlib

/-! SATProbe1: machine-model and small-instance sanity checks for the
SubexponentialSAT challenge. Definitions below are verbatim copies of
ComparatorChallenges/SubexponentialSAT.lean lines 3-189 (no OAI import). -/

namespace OAI.Algorithms.SubexponentialSAT.BinaryArithmetic

def bitVal (b : Bool) : ℕ := if b then 1 else 0

def toNat : List Bool → ℕ
  | [] => 0
  | b :: bs => bitVal b + 2 * toNat bs

end OAI.Algorithms.SubexponentialSAT.BinaryArithmetic

namespace OAI.Algorithms.SubexponentialSAT.SAT

universe u

abbrev Assignment (V : Type u) := V → Bool

structure Literal (V : Type u) where
  «variable» : V
  positive : Bool
  deriving DecidableEq

abbrev Clause (V : Type u) := Finset (Literal V)
abbrev CNF (V : Type u) := Finset (Clause V)

variable {V : Type u} [DecidableEq V]

def Literal.eval (a : Assignment V) (l : Literal V) : Bool :=
  a l.variable == l.positive

def Clause.eval (a : Assignment V) (C : Clause V) : Bool :=
  decide (∃ l ∈ C, l.eval a = true)

def CNF.eval (a : Assignment V) (F : CNF V) : Bool :=
  decide (∀ C ∈ F, C.eval a = true)

def WidthAtMost (k : ℕ) (F : CNF V) : Prop := ∀ C ∈ F, C.card ≤ k

section Finite

variable [Fintype V]

def satisfyingAssignments (F : CNF V) : Finset (Assignment V) :=
  Finset.univ.filter fun a => F.eval a = true

def count (F : CNF V) : ℕ := (satisfyingAssignments F).card

end Finite

end OAI.Algorithms.SubexponentialSAT.SAT

namespace OAI.Algorithms.SubexponentialSAT.Encoding

def encodeNat (n : ℕ) : List Bool := List.replicate n true ++ [false]

def frame (bits : List Bool) : List Bool :=
  bits.foldr (fun b rest => true :: b :: rest) [false]

def encodeList {α : Type*} (enc : α → List Bool) : List α → List Bool
  | [] => [false]
  | a :: as => true :: (frame (enc a) ++ encodeList enc as)

def literalCode {n : ℕ} (l : SAT.Literal (Fin n)) : ℕ :=
  2 * l.variable.val + if l.positive then 1 else 0

def clauseNumbers {n : ℕ} (C : SAT.Clause (Fin n)) : List ℕ :=
  (C.image literalCode).sort (· ≤ ·)

def cnfNumbers {n : ℕ} (F : SAT.CNF (Fin n)) : List (List ℕ) :=
  (F.image clauseNumbers).sort (· ≤ ·)

def encodeCNFBody {n : ℕ} (F : SAT.CNF (Fin n)) : List Bool :=
  encodeList (encodeList encodeNat) (cnfNumbers F)

def encodeCNF {n : ℕ} (F : SAT.CNF (Fin n)) : List Bool :=
  encodeNat n ++ encodeCNFBody F

def formulaBitLength {n : ℕ} (F : SAT.CNF (Fin n)) : ℕ := (encodeCNF F).length

end OAI.Algorithms.SubexponentialSAT.Encoding

namespace OAI.Algorithms.SubexponentialSAT.Computation

universe u

inductive Trace {α : Type u} (step : α → Option α) : ℕ → α → α → Prop
  | refl (a : α) : Trace step 0 a a
  | cons {n : ℕ} {a b c : α} :
      step a = some b → Trace step n b c → Trace step (n + 1) a c

structure PrimitiveMachine where
  tapeCount : ℕ
  stateCount : ℕ
  inputTape : Fin tapeCount
  start : Fin stateCount
  scan : Fin stateCount → Fin tapeCount
  transition : Fin stateCount → Option Bool →
    Bool ⊕ (Fin stateCount × Turing.TM0.Stmt (Option Bool))

namespace PrimitiveMachine

structure Cfg (machine : PrimitiveMachine) where
  state : Bool ⊕ Fin machine.stateCount
  tapes : Fin machine.tapeCount → Turing.Tape (Option Bool)

def step (machine : PrimitiveMachine) (c : machine.Cfg) : Option machine.Cfg :=
  match c.state with
  | .inl _ => none
  | .inr q =>
    let tapeIndex := machine.scan q
    match machine.transition q (c.tapes tapeIndex).head with
    | .inl answer => some ⟨.inl answer, c.tapes⟩
    | .inr (q', action) =>
      let nextTape :=
        match action with
        | .move direction => (c.tapes tapeIndex).move direction
        | .write symbol => (c.tapes tapeIndex).write symbol
      some ⟨.inr q', Function.update c.tapes tapeIndex nextTape⟩

def init (machine : PrimitiveMachine) (input : List Bool) : machine.Cfg :=
  ⟨.inr machine.start, fun k =>
    if k = machine.inputTape then Turing.Tape.mk₁ (input.map some)
    else Turing.Tape.mk₁ []⟩

end PrimitiveMachine

end OAI.Algorithms.SubexponentialSAT.Computation

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace

open OAI.Algorithms.SubexponentialSAT.Computation

def countWord (a : ℕ) : List Bool := if a = 0 then [false] else a.bits

structure LocatedCfg (machine : PrimitiveMachine) where
  config : machine.Cfg
  position : Fin machine.tapeCount → ℤ
  lower : Fin machine.tapeCount → ℤ
  upper : Fin machine.tapeCount → ℤ

def locatedInit (machine : PrimitiveMachine) (input : List Bool) : LocatedCfg machine where
  config := machine.init input
  position _ := 0
  lower _ := 0
  upper i := if i = machine.inputTape then Int.ofNat (input.length - 1) else 0

def headDisplacement : Turing.TM0.Stmt (Option Bool) → ℤ
  | .move .left => -1
  | .move .right => 1
  | .write _ => 0

def LocatedCfg.monitor {machine : PrimitiveMachine} (c : LocatedCfg machine)
    (config : machine.Cfg) : LocatedCfg machine :=
  Sum.elim
    (fun _ => { c with config })
    (fun q =>
      Sum.elim
        (fun _ => { c with config })
        (fun targetAction =>
          let action := targetAction.2
          let i := machine.scan q
          let position := c.position i + headDisplacement action
          { config
            position := Function.update c.position i position
            lower := Function.update c.lower i (min (c.lower i) position)
            upper := Function.update c.upper i (max (c.upper i) position) })
        (machine.transition q (c.config.tapes (machine.scan q)).head))
    c.config.state

def locatedStep (machine : PrimitiveMachine) (c : LocatedCfg machine) :
    Option (LocatedCfg machine) :=
  (machine.step c.config).map c.monitor

def visitedSpace {machine : PrimitiveMachine} (c : LocatedCfg machine) : ℕ :=
  ∑ i, (c.upper i - c.lower i + 1).toNat

end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace

/-! ## Probe lemmas -/

namespace SATProbe1

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace

/-- (M1) A halted configuration has no successor. -/
theorem step_halted (M : PrimitiveMachine) (c : M.Cfg) (b : Bool)
    (h : c.state = .inl b) : M.step c = none := by
  simp [PrimitiveMachine.step, h]

/-- (M2) One step changes at most the single scanned tape. -/
theorem step_only_scanned_tape (M : PrimitiveMachine) (c c' : M.Cfg)
    (q : Fin M.stateCount) (hq : c.state = .inr q) (h : M.step c = some c') :
    ∀ i, i ≠ M.scan q → c'.tapes i = c.tapes i := by
  intro i hi
  unfold PrimitiveMachine.step at h
  rw [hq] at h
  simp only at h
  split at h
  · cases h; rfl
  · cases h
    simp [Function.update_of_ne hi]

/-- (M3) On the scanned tape a step is: nothing, one head move, or one write. -/
theorem step_scanned_tape (M : PrimitiveMachine) (c c' : M.Cfg)
    (q : Fin M.stateCount) (hq : c.state = .inr q) (h : M.step c = some c') :
    c'.tapes (M.scan q) = c.tapes (M.scan q) ∨
    (∃ d, c'.tapes (M.scan q) = (c.tapes (M.scan q)).move d) ∨
    (∃ s, c'.tapes (M.scan q) = (c.tapes (M.scan q)).write s) := by
  unfold PrimitiveMachine.step at h
  rw [hq] at h
  simp only at h
  split at h
  · cases h; exact Or.inl rfl
  · rename_i q' action _
    cases h
    cases action with
    | move d => exact Or.inr (Or.inl ⟨d, by simp⟩)
    | write s => exact Or.inr (Or.inr ⟨s, by simp⟩)

/-- (M4) Traces of a deterministic step function are unique. -/
theorem trace_det {α : Type*} {step : α → Option α} :
    ∀ {n : ℕ} {a b b' : α}, Trace step n a b → Trace step n a b' → b = b' := by
  intro n a b b' h1 h2
  induction h1 generalizing b' with
  | refl a => cases h2; rfl
  | cons hs _ ih =>
    cases h2 with
    | cons hs' h2' =>
      rw [hs] at hs'
      cases hs'
      exact ih h2'

/-- (M5) If a run of length `n` ends in a stuck (halted) configuration, every
trace from the same start has length at most `n`: `time` is the halting time. -/
theorem trace_le_of_stuck {α : Type*} {step : α → Option α} :
    ∀ {n : ℕ} {a c : α}, Trace step n a c → step c = none →
      ∀ {m : ℕ} {b : α}, Trace step m a b → m ≤ n := by
  intro n a c h hstuck
  induction h with
  | refl a =>
    intro m b h2
    cases h2 with
    | refl => exact le_refl _
    | cons hs _ => rw [hstuck] at hs; cases hs
  | cons hs _ ih =>
    intro m b h2
    cases h2 with
    | refl => exact Nat.zero_le _
    | cons hs' h2' =>
      rw [hs] at hs'
      cases hs'
      exact Nat.succ_le_succ (ih hstuck h2')

/-- (M6) The located (space-monitored) step has exactly the machine's
configuration dynamics. -/
theorem locatedStep_config (M : PrimitiveMachine) (c c' : LocatedCfg M)
    (h : locatedStep M c = some c') : M.step c.config = some c'.config := by
  unfold locatedStep at h
  rcases hs : M.step c.config with _ | d
  · rw [hs] at h; cases h
  · rw [hs] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    congr 1
    unfold LocatedCfg.monitor
    rcases c.config.state with b | q
    · rfl
    · simp only [Sum.elim_inr]
      rcases M.transition q (c.config.tapes (M.scan q)).head with b | ta
      · rfl
      · rfl

/-- A trivial one-tape machine that halts at once answering `true`. -/
def haltTrue : PrimitiveMachine where
  tapeCount := 1
  stateCount := 1
  inputTape := 0
  start := 0
  scan := fun _ => 0
  transition := fun _ _ => .inl true

/-- (M7) Its run: exactly one step, ending halted with answer `true`. -/
theorem haltTrue_run (input : List Bool) :
    ∃ final, Trace (locatedStep haltTrue) 1 (locatedInit haltTrue input) final ∧
      final.config.state = .inl true := by
  refine ⟨(locatedInit haltTrue input).monitor
      ⟨.inl true, (locatedInit haltTrue input).config.tapes⟩, ?_, ?_⟩
  · refine Trace.cons ?_ (Trace.refl _)
    rfl
  · rfl

/-- (M8) The visited-space measure counts the whole input region at time 0. -/
theorem visited_init_input :
    visitedSpace (locatedInit haltTrue [true, false, true, true]) = 4 := by
  decide

/-! ### Small-instance semantics -/

def x0 : SAT.Literal (Fin 2) := ⟨0, true⟩
def x1 : SAT.Literal (Fin 2) := ⟨1, true⟩
def nx0 : SAT.Literal (Fin 2) := ⟨0, false⟩

/-- F1 = (x0 ∨ x1) on 2 declared variables. -/
def F1 : SAT.CNF (Fin 2) := {{x0, x1}}
/-- F2 = (x0 ∨ x1) ∧ (¬x0) on 2 declared variables. -/
def F2 : SAT.CNF (Fin 2) := {{x0, x1}, {nx0}}
/-- F3 = empty clause, unsatisfiable. -/
def F3 : SAT.CNF (Fin 2) := {∅}
/-- F4 = empty CNF on 3 declared variables (counts all 2^3 assignments). -/
def F4 : SAT.CNF (Fin 3) := ∅

theorem count_F1 : SAT.count F1 = 3 := by decide
theorem count_F2 : SAT.count F2 = 1 := by decide
theorem count_F3 : SAT.count F3 = 0 := by decide
theorem count_F4 : SAT.count F4 = 8 := by decide

theorem countWord_small :
    countWord 0 = [false] ∧ countWord 1 = [true] ∧ countWord 6 = [false, true, true] ∧
    countWord 8 = [false, false, false, true] := by
  decide

theorem toNat_countWord_small :
    BinaryArithmetic.toNat (countWord 6) = 6 ∧ BinaryArithmetic.toNat (countWord 8) = 8 := by
  decide

theorem encodeNat_length (n : ℕ) : (Encoding.encodeNat n).length = n + 1 := by
  simp [Encoding.encodeNat]

theorem frame_length (bits : List Bool) :
    (Encoding.frame bits).length = 2 * bits.length + 1 := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    simp only [Encoding.frame, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih]; ring

#eval Encoding.cnfNumbers F2
#eval Encoding.encodeCNF F1
#eval Encoding.formulaBitLength F1
#eval Encoding.formulaBitLength F2

end SATProbe1

#print axioms SATProbe1.step_halted
#print axioms SATProbe1.step_only_scanned_tape
#print axioms SATProbe1.step_scanned_tape
#print axioms SATProbe1.trace_det
#print axioms SATProbe1.trace_le_of_stuck
#print axioms SATProbe1.locatedStep_config
#print axioms SATProbe1.haltTrue_run
#print axioms SATProbe1.visited_init_input
#print axioms SATProbe1.count_F1
#print axioms SATProbe1.count_F2
#print axioms SATProbe1.count_F3
#print axioms SATProbe1.count_F4
#print axioms SATProbe1.countWord_small
#print axioms SATProbe1.toNat_countWord_small
#print axioms SATProbe1.frame_length
