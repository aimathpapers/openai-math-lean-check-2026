import Mathlib

/-! Probe 2 for challenge HoneycombBridgeMassSupport (family 237).
Definitions copied verbatim from ComparatorChallenges/HoneycombBridgeMassSupport.lean
(only those needed for `bridgeMass`), in a fresh namespace. Mathlib only.
Main result: an exact small case, `bridgeMass 1 = 2 (sqrt 2 - 1)`, obtained by
classifying every strict bridge of height one (it runs straight left or straight
right along the single row and stops at a down-triangle). This tests that the path
sum is finite and positive at h = 1, that both terminal directions are summed, and
that the weight is kappa^(number of centres). -/

namespace HoneycombProbe2
open scoped ENNReal

abbrev Center := ℤ × ℤ × Bool

def up (i j : ℤ) : Center := (i, j, true)
def down (i j : ℤ) : Center := (i, j, false)

/-- Adjacency across a full triangular edge. -/
def Adj (v w : Center) : Prop :=
  if v.2.2 then
    w.2.2 = false ∧ ((w.1 = v.1 ∧ w.2.1 = v.2.1) ∨
      (w.1 = v.1 ∧ w.2.1 = v.2.1 - 1) ∨
      (w.1 = v.1 - 1 ∧ w.2.1 = v.2.1))
  else
    w.2.2 = true ∧ ((w.1 = v.1 ∧ w.2.1 = v.2.1) ∨
      (w.1 = v.1 ∧ w.2.1 = v.2.1 + 1) ∨
      (w.1 = v.1 + 1 ∧ w.2.1 = v.2.1))

/-- A simple center trace, with no premature boundary exit. -/
def IsTrace (D : Set Center) (p : List Center) : Prop :=
  p.Nodup ∧ p.IsChain Adj ∧ ∀ v ∈ p, v ∈ D

noncomputable def kappa : ℝ := (2 + Real.sqrt 2) ^ (-(1 : ℝ) / 2)

/-- Length counts centers; the port half-edges contribute no factors. -/
noncomputable def weight (p : List Center) : ℝ≥0∞ :=
  ENNReal.ofReal (kappa ^ p.length)

/-- The source's strip and tilt-compatible terminal support. -/
def strip (h : ℕ) : Set Center := {v | 0 ≤ v.2.1 ∧ v.2.1 < (h : ℤ)}
def StrictBridge (h : ℕ) :=
  {p : List Center // IsTrace (strip h) p ∧ p.head? = some (up 0 0) ∧
    ∃ i : ℤ, p.getLast? = some (down i ((h : ℤ) - 1))}
noncomputable def bridgeMass (h : ℕ) : ℝ≥0∞ :=
  if h = 0 then 1 else ∑' p : StrictBridge h, weight p.val

/-! ## kappa -/

theorem kappa_eq : kappa = 1 / Real.sqrt (2 + Real.sqrt 2) := by
  have h : (0:ℝ) ≤ 2 + Real.sqrt 2 := by positivity
  rw [kappa, show (-(1:ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg h,
    Real.sqrt_eq_rpow (2 + Real.sqrt 2)]
  exact (one_div _).symm

theorem kappa_pos : 0 < kappa := by
  rw [kappa_eq]; positivity

theorem kappa_sq : kappa ^ 2 = 1 / (2 + Real.sqrt 2) := by
  rw [kappa_eq, div_pow, one_pow, Real.sq_sqrt (by positivity)]

theorem kappa_sq_lt_one : kappa ^ 2 < 1 := by
  have h2 : 0 < Real.sqrt 2 := by positivity
  rw [kappa_sq, div_lt_one (by positivity)]; linarith

/-! ## Integer encoding of the centres of one row -/

def enc (v : Center) : ℤ := 2 * v.1 + (if v.2.2 then 0 else 1)
def dec (z : ℤ) : Center := if z % 2 = 0 then up (z / 2) 0 else down (z / 2) 0

theorem dec_even (i : ℤ) : dec (2 * i) = up i 0 := by
  have h1 : (2 * i) % 2 = 0 := by omega
  have h2 : (2 * i) / 2 = i := by omega
  rw [dec, if_pos h1, h2]

theorem dec_odd (i : ℤ) : dec (2 * i + 1) = down i 0 := by
  have h1 : ¬ (2 * i + 1) % 2 = 0 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  rw [dec, if_neg h1, h2]

theorem dec_zero : dec 0 = up 0 0 := by simpa using dec_even 0

theorem enc_up (i j : ℤ) : enc (up i j) = 2 * i := by simp [enc, up]
theorem enc_down (i j : ℤ) : enc (down i j) = 2 * i + 1 := by simp [enc, down]

@[simp] theorem dec_row (z : ℤ) : (dec z).2.1 = 0 := by
  unfold dec; split_ifs <;> rfl

theorem dec_enc {v : Center} (hv : v.2.1 = 0) : dec (enc v) = v := by
  obtain ⟨i, j, b⟩ := v
  simp only at hv
  subst hv
  cases b
  · exact (congrArg dec (enc_down i 0)).trans (dec_odd i)
  · exact (congrArg dec (enc_up i 0)).trans (dec_even i)

@[simp] theorem enc_dec (z : ℤ) : enc (dec z) = z := by
  rcases Int.even_or_odd' z with ⟨k, rfl | rfl⟩
  · rw [dec_even, enc_up]
  · rw [dec_odd, enc_down]

theorem adj_symm (v w : Center) (h : Adj v w) : Adj w v := by
  obtain ⟨a, b, c⟩ := v
  obtain ⟨a', b', c'⟩ := w
  cases c <;> cases c' <;> simp [Adj] at h ⊢ <;> omega

/-- Every honeycomb step changes the encoding by exactly one (in any row). -/
theorem adj_enc {v w : Center} (h : Adj v w) : enc w = enc v + 1 ∨ enc w = enc v - 1 := by
  obtain ⟨a, b, c⟩ := v
  obtain ⟨a', b', c'⟩ := w
  cases c <;> cases c' <;> simp [Adj, enc] at h ⊢ <;> omega

theorem adj_dec_succ (z : ℤ) : Adj (dec z) (dec (z + 1)) := by
  rcases Int.even_or_odd' z with ⟨k, rfl | rfl⟩
  · rw [dec_even, dec_odd]; simp [Adj, up, down]
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, dec_odd, dec_even]; simp [Adj, up, down]

theorem adj_dec_pred (z : ℤ) : Adj (dec (z + 1)) (dec z) := adj_symm _ _ (adj_dec_succ z)

theorem map_dec_enc : ∀ l : List Center, (∀ v ∈ l, v.2.1 = 0) → (l.map enc).map dec = l
  | [], _ => rfl
  | v :: l, h => by
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨dec_enc (h v (by simp)), map_dec_enc l (fun w hw => h w (by simp [hw]))⟩

/-! ## Self-avoiding +-1 walks on the integers are monotone -/

theorem mono : ∀ l : List ℤ, l.IsChain (fun a b => b = a + 1 ∨ b = a - 1) → l.Nodup →
    l.IsChain (fun a b => b = a + 1) ∨ l.IsChain (fun a b => b = a - 1)
  | [], _, _ => Or.inl List.IsChain.nil
  | [a], _, _ => Or.inl (List.IsChain.singleton a)
  | [a, b], h, _ => by
      rw [List.isChain_pair] at h
      rcases h with h | h
      · exact Or.inl (List.isChain_pair.mpr h)
      · exact Or.inr (List.isChain_pair.mpr h)
  | a :: b :: c :: l, h, hn => by
      rw [List.isChain_cons_cons] at h
      have hn' : (b :: c :: l).Nodup := hn.of_cons
      have hac : a ≠ c := by
        intro hac
        have hmem : a ∈ b :: c :: l := by simp [hac]
        exact (List.nodup_cons.mp hn).1 hmem
      rcases mono (b :: c :: l) h.2 hn' with ih | ih
      · have hbc : c = b + 1 := (List.isChain_cons_cons.mp ih).1
        left
        refine List.isChain_cons_cons.mpr ⟨?_, ih⟩
        rcases h.1 with h1 | h1
        · exact h1
        · exfalso; apply hac; omega
      · have hbc : c = b - 1 := (List.isChain_cons_cons.mp ih).1
        right
        refine List.isChain_cons_cons.mpr ⟨?_, ih⟩
        rcases h.1 with h1 | h1
        · exfalso; apply hac; omega
        · exact h1

theorem chain_eq_ray (s : ℤ) : ∀ (l : List ℤ) (a : ℤ), l.IsChain (fun x y => y = x + s) →
    l.head? = some a → l = (List.range l.length).map (fun k : ℕ => a + s * k)
  | [], a, _, h => by simp at h
  | [x], a, _, h => by
      have hx : x = a := by simpa using h
      simp [hx]
  | x :: y :: m, a, hc, h => by
      have hx : x = a := by simpa using h
      rw [← hx]
      obtain ⟨rfl, hc2⟩ := List.isChain_cons_cons.mp hc
      have ih := chain_eq_ray s ((x + s) :: m) (x + s) hc2 rfl
      have hlen : (x :: (x + s) :: m).length = ((x + s) :: m).length + 1 := rfl
      rw [hlen, List.range_succ_eq_map, List.map_cons, List.map_map]
      conv_lhs => rw [ih]
      congr 1
      · simp
      · apply List.map_congr_left
        intro k _
        simp only [Function.comp_apply]
        push_cast
        ring

/-! ## The explicit height-one bridges -/

def sgn (b : Bool) : ℤ := if b then 1 else -1

def rayList (b : Bool) (n : ℕ) : List Center :=
  (List.range (2 * n + 1 + 1)).map (fun k : ℕ => dec (sgn b * k))

theorem rayList_length (b : Bool) (n : ℕ) : (rayList b n).length = 2 * n + 1 + 1 := by
  simp [rayList]

theorem rayList_last (b : Bool) (n : ℕ) :
    (rayList b n).getLast? = some (dec (sgn b * ((2 * n + 1 : ℕ) : ℤ))) := by
  simp [rayList, List.range_succ]

theorem rayList_valid (b : Bool) (n : ℕ) :
    IsTrace (strip 1) (rayList b n) ∧ (rayList b n).head? = some (up 0 0) ∧
      ∃ i : ℤ, (rayList b n).getLast? = some (down i (((1 : ℕ) : ℤ) - 1)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold rayList
    refine List.Nodup.map ?_ List.nodup_range
    intro k k' hk
    have h := congrArg enc hk
    simp only [enc_dec] at h
    cases b <;> simp [sgn] at h <;> omega
  · rw [rayList, List.isChain_map, List.isChain_range]
    intro m _
    cases b
    · simp only [sgn, Bool.false_eq_true, ↓reduceIte, Nat.succ_eq_add_one, Nat.cast_add,
        Nat.cast_one]
      have h := adj_dec_pred (-(m : ℤ) - 1)
      convert h using 2 <;> ring
    · simp only [sgn, ↓reduceIte, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
      have h := adj_dec_succ (m : ℤ)
      convert h using 2 <;> ring
  · intro v hv
    rw [rayList, List.mem_map] at hv
    obtain ⟨k, _, rfl⟩ := hv
    exact ⟨by simp, by simp⟩
  · rw [rayList, List.range_succ_eq_map]
    simp [dec_zero]
  · rw [rayList_last]
    cases b
    · refine ⟨-(n : ℤ) - 1, ?_⟩
      have h : sgn false * (((2 * n + 1 : ℕ)) : ℤ) = 2 * (-(n : ℤ) - 1) + 1 := by
        simp only [sgn, Bool.false_eq_true, ↓reduceIte]; push_cast; ring
      rw [h, dec_odd]; simp
    · refine ⟨n, ?_⟩
      have h : sgn true * (((2 * n + 1 : ℕ)) : ℤ) = 2 * (n : ℤ) + 1 := by
        simp only [sgn, ↓reduceIte]; push_cast; ring
      rw [h, dec_odd]; simp

def rayBridge (b : Bool) (n : ℕ) : StrictBridge 1 := ⟨rayList b n, rayList_valid b n⟩

theorem rayList_inj {b b' : Bool} {n n' : ℕ} (h : rayList b n = rayList b' n') :
    b = b' ∧ n = n' := by
  have hn : n = n' := by
    have := congrArg List.length h
    rw [rayList_length, rayList_length] at this
    omega
  subst hn
  refine ⟨?_, rfl⟩
  have h2 := congrArg List.getLast? h
  rw [rayList_last, rayList_last] at h2
  have h3 := congrArg enc (Option.some_injective _ h2)
  rw [enc_dec, enc_dec] at h3
  cases b <;> cases b' <;> first | rfl | (exfalso; simp [sgn] at h3 <;> omega)

/-! ## Classification: every strict bridge of height one is a `rayList` -/

theorem classify (p : StrictBridge 1) : ∃ b n, p.val = rayList b n := by
  obtain ⟨l, ⟨hnd, hch, hmem⟩, hhead, i, hlast⟩ := p
  dsimp only
  have hrow : ∀ v ∈ l, v.2.1 = 0 := fun v hv => by
    have h := hmem v hv
    change 0 ≤ v.2.1 ∧ v.2.1 < ((1 : ℕ) : ℤ) at h
    omega
  have hl : (l.map enc).map dec = l := map_dec_enc l hrow
  have hqc : (l.map enc).IsChain (fun x y => y = x + 1 ∨ y = x - 1) :=
    (List.isChain_map enc).mpr (hch.imp (fun _ _ h => adj_enc h))
  have hqn : (l.map enc).Nodup := List.Nodup.map_on (fun x hx y hy hxy => by
      rw [← dec_enc (hrow x hx), ← dec_enc (hrow y hy), hxy]) hnd
  have hqh : (l.map enc).head? = some 0 := by
    rw [List.head?_map, hhead]; simp [enc, up]
  obtain ⟨s, hs, hq⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      l.map enc = (List.range (l.map enc).length).map (fun k : ℕ => 0 + s * k) := by
    rcases mono _ hqc hqn with h | h
    · exact ⟨1, Or.inl rfl, chain_eq_ray 1 _ 0 h hqh⟩
    · exact ⟨-1, Or.inr rfl,
        chain_eq_ray (-1) _ 0 (h.imp (fun _ _ hh => by rw [hh]; ring)) hqh⟩
  have hl2 : l = (List.range l.length).map (fun k : ℕ => dec (s * k)) := by
    conv_lhs => rw [← hl, hq]
    rw [List.map_map, List.length_map]
    apply List.map_congr_left
    intro k _
    simp
  have hpos : 0 < l.length := List.length_pos_of_mem (List.mem_of_mem_head? hhead)
  obtain ⟨n, hn⟩ : ∃ n, l.length = n + 1 := ⟨l.length - 1, by omega⟩
  rw [hn] at hl2
  have hlast2 : l.getLast? = some (dec (s * n)) := by
    rw [hl2]; simp [List.range_succ]
  rw [hlast2] at hlast
  have hdown : dec (s * n) = down i 0 := by simpa using hlast
  have he := congrArg enc hdown
  rw [enc_dec, enc_down] at he
  obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by rcases hs with rfl | rfl <;> omega⟩
  rcases hs with rfl | rfl
  · refine ⟨true, m, ?_⟩
    rw [hl2, rayList, hm]
    simp [sgn]
  · refine ⟨false, m, ?_⟩
    rw [hl2, rayList, hm]
    simp [sgn]

theorem rayBridge_bijective : Function.Bijective (fun x : Bool × ℕ => rayBridge x.1 x.2) := by
  constructor
  · rintro ⟨b, n⟩ ⟨b', n'⟩ h
    have h' : rayList b n = rayList b' n' := congrArg Subtype.val h
    obtain ⟨rfl, rfl⟩ := rayList_inj h'
    rfl
  · intro p
    obtain ⟨b, n, h⟩ := classify p
    exact ⟨(b, n), Subtype.ext h.symm⟩

noncomputable def rayEquiv : Bool × ℕ ≃ StrictBridge 1 :=
  Equiv.ofBijective _ rayBridge_bijective

/-! ## The exact value -/

/-- `B_1 = 2 kappa^2 / (1 - kappa^2) = 2 (sqrt 2 - 1) ≈ 0.828`. -/
theorem bridgeMass_one : bridgeMass 1 = ENNReal.ofReal (2 * (Real.sqrt 2 - 1)) := by
  rw [bridgeMass, if_neg one_ne_zero,
    ← Equiv.tsum_eq rayEquiv (fun p : StrictBridge 1 => weight p.val)]
  have hw : ∀ x : Bool × ℕ, weight (rayEquiv x).val =
      ENNReal.ofReal (kappa ^ 2 * (kappa ^ 2) ^ x.2) := by
    rintro ⟨b, n⟩
    show ENNReal.ofReal (kappa ^ (rayList b n).length) = _
    rw [rayList_length]
    congr 1
    ring
  simp_rw [hw]
  rw [ENNReal.tsum_prod (f := fun _ n => ENNReal.ofReal (kappa ^ 2 * (kappa ^ 2) ^ n)),
    tsum_bool]
  have hk2 : 0 ≤ kappa ^ 2 := by positivity
  have hk2' : kappa ^ 2 < 1 := kappa_sq_lt_one
  have hsum : ∑' n : ℕ, ENNReal.ofReal (kappa ^ 2 * (kappa ^ 2) ^ n) =
      ENNReal.ofReal (kappa ^ 2 * (1 - kappa ^ 2)⁻¹) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((summable_geometric_of_lt_one hk2 hk2').mul_left _), tsum_mul_left,
      tsum_geometric_of_lt_one hk2 hk2']
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 2 := by positivity
  have ha : kappa ^ 2 * (1 - kappa ^ 2)⁻¹ = Real.sqrt 2 - 1 := by
    have hne : 1 - kappa ^ 2 ≠ 0 := by linarith
    rw [mul_inv_eq_iff_eq_mul₀ hne, kappa_sq]
    have hd : (2 + Real.sqrt 2) ≠ 0 := by positivity
    field_simp
    nlinarith [h2, hs]
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith [h2, hs]
  rw [hsum, ha, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1
  ring

end HoneycombProbe2

#print axioms HoneycombProbe2.mono
#print axioms HoneycombProbe2.classify
#print axioms HoneycombProbe2.rayBridge_bijective
#print axioms HoneycombProbe2.bridgeMass_one
