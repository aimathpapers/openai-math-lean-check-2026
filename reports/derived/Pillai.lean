/-
Written by the checking session (not part of the repository under test).

Pillai's conjecture under abc: for every integer `k ≥ 1` the equation `b ^ y = a ^ x + k` has only
finitely many solutions `(a, b, x, y)` with `a, b, x, y ≥ 2`.  Equivalently, only finitely many
perfect powers `n` have `n + k` also a perfect power, and so the gaps between consecutive perfect
powers tend to infinity (both corollaries are proved below).

Status (RECALLED, not re-checked here): conjectured by S. S. Pillai (1936).  Open unconditionally
for every `k ≥ 2`; the case `k = 1` is Catalan's conjecture, proved by P. Mihăilescu (2002), whose
only solution is `3 ^ 2 = 2 ^ 3 + 1`.  That abc implies Pillai's conjecture is a folklore
consequence of abc stated in the survey literature (e.g. M. Waldschmidt, "Perfect powers: Pillai's
works and their developments", 2009); who first observed it was not checked here.

Structure (self-contained; `AbcHyp` is re-declared here, identical to `Check/Derived/Brocard.lean`):
* `AbcHyp` is the abc statement with Mathlib notions only (radical = `primeFactors.prod id`), so
  `pillai_finite_of_abc` and its corollaries depend on nothing from the library under test.
* `abcHyp` derives `AbcHyp` from `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`.
* `pillai_finite := pillai_finite_of_abc abcHyp`, and likewise for the corollaries.

Proof: let `N = b ^ y = a ^ x + k`.
* If `x = y = 2` then `(b - a)(b + a) = k`, so `b ≤ k` and `N ≤ k ^ 2`.
* Otherwise write `a ^ x = A g`, `k = B g` with `g = gcd(a ^ x, k)` and `A, B` coprime, so
  `A + B = C` with `N = C g`.  Every prime of `A B C` divides `a k b`, so `rad(A B C) ≤ a k b`.
  abc with `ε = 1/6`, raised to the 6th power (`abc_nat`), gives `C ^ 6 < M rad(ABC) ^ 7` for an
  integer `M`, hence `N ^ 6 < M (a b) ^ 7 k ^ 13`.  Since `a ^ x ≤ N`, `b ^ y = N` and
  `6 (x + y) ≤ 5 x y`, we get `(a b) ^ (6 x y) ≤ N ^ (5 x y)`, i.e. `(a b) ^ 6 ≤ N ^ 5`.  Raising to
  the 6th power: `N ^ 36 < M ^ 6 k ^ 78 N ^ 35`, so `N < M ^ 6 k ^ 78`.
* Then `a, b ≤ N` and `x < 2 ^ x ≤ a ^ x ≤ N`, `y < 2 ^ y ≤ N`: the solutions lie in a finite box.
All exponent bookkeeping is done in `ℕ`; real powers appear only in `abc_nat`.
-/
import Mathlib
import OAI.NumberTheory.ABC.Main

namespace G9Derived.PillaiEq

/-- The abc conjecture (form `abc.variants.lt_constant_mul`), stated with Mathlib notions only:
for every `ε > 0` there is `K` such that every pairwise coprime triple of positive integers with
`a + b = c` satisfies `c < K * rad(abc) ^ (1 + ε)`, where `rad(n) = n.primeFactors.prod id`. -/
def AbcHyp : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)

/-! ### abc in integer form, and radical bounds (Mathlib only) -/

/-- abc with `ε = 1 / n`, raised to the `n`-th power, with an integer constant `M`:
`c ^ n < M * rad(abc) ^ (n + 1)`. -/
lemma abc_nat (h : AbcHyp) (n : ℕ) (hn : 0 < n) : ∃ M : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c ^ n < M * ((a * b * c).primeFactors.prod id) ^ (n + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨K, hK⟩ := h (1 / n) (by positivity)
  refine ⟨⌈K ^ n⌉₊, fun a b c ha hb hc hpair habc => ?_⟩
  have h1 := hK a b c ha hb hc hpair habc
  set R : ℕ := (a * b * c).primeFactors.prod id with hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have h2 : (c : ℝ) ^ n < (K * (R : ℝ) ^ (1 + 1 / (n : ℝ))) ^ n :=
    pow_lt_pow_left₀ h1 hc0.le hn.ne'
  have hpow : ((R : ℝ) ^ (1 + 1 / (n : ℝ))) ^ n = (R : ℝ) ^ (n + 1) := by
    rw [← Real.rpow_mul_natCast hR0, show (1 + 1 / (n : ℝ)) * (n : ℝ) = ((n + 1 : ℕ) : ℝ) by
      rw [add_mul, one_mul, one_div, inv_mul_cancel₀ hn'.ne']; push_cast; ring, Real.rpow_natCast]
  rw [mul_pow, hpow] at h2
  have h3 : ((c ^ n : ℕ) : ℝ) < ((⌈K ^ n⌉₊ * R ^ (n + 1) : ℕ) : ℝ) := by
    push_cast
    calc (c : ℝ) ^ n < K ^ n * (R : ℝ) ^ (n + 1) := h2
      _ ≤ (⌈K ^ n⌉₊ : ℝ) * (R : ℝ) ^ (n + 1) := by gcongr; exact Nat.le_ceil _
  exact_mod_cast h3

/-- If `a, b` are coprime and `a + b = c`, then `a, b, c` are pairwise coprime. -/
theorem pairwise_of_coprime {a b c : ℕ} (hab : Nat.Coprime a b) (hc : a + b = c) :
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
  have hac : Nat.Coprime a c := by rw [← hc]; simpa using hab
  have hbc : Nat.Coprime b c := by rw [← hc]; simpa using hab.symm
  intro u hu v hv huv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | exact absurd rfl huv | assumption | exact Nat.Coprime.symm ‹_›

/-- `rad(A B C) ≤ a k b` when `A ∣ a ^ x`, `B ∣ k` and `C ∣ b ^ y`. -/
lemma rad_le_of_dvd {A B C a b k x y : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hA : A ∣ a ^ x) (hB : B ∣ k) (hC : C ∣ b ^ y) :
    (A * B * C).primeFactors.prod id ≤ a * k * b := by
  have hsub : (A * B * C).primeFactors ⊆ (a * k * b).primeFactors := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ a ^ x * k * b ^ y :=
      (Nat.dvd_of_mem_primeFactors hp).trans (mul_dvd_mul (mul_dvd_mul hA hB) hC)
    refine Nat.mem_primeFactors.2 ⟨hpp, ?_, by positivity⟩
    rcases (Nat.Prime.dvd_mul hpp).1 hdvd with h1 | h1
    · rcases (Nat.Prime.dvd_mul hpp).1 h1 with h2 | h2
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (hpp.dvd_of_dvd_pow h2) _) _
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left h2 _) _
    · exact Dvd.dvd.mul_left (hpp.dvd_of_dvd_pow h1) _
  calc (A * B * C).primeFactors.prod id ≤ (a * k * b).primeFactors.prod id :=
        Nat.le_of_dvd (Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
          (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    _ ≤ a * k * b := Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)

/-! ### Pillai's equation from abc (Mathlib only) -/

/-- Under abc there is an integer `M` such that every solution of `b ^ y = a ^ x + k` with
`a, b, x, y ≥ 2` has `b ^ y ≤ M ^ 6 * k ^ 78 + k ^ 2`. -/
lemma bound_of_abc (h : AbcHyp) : ∃ M : ℕ, ∀ k a b x y : ℕ, 0 < k → 2 ≤ a → 2 ≤ b → 2 ≤ x →
    2 ≤ y → b ^ y = a ^ x + k → b ^ y ≤ M ^ 6 * k ^ 78 + k ^ 2 := by
  obtain ⟨M, hM⟩ := abc_nat h 6 (by norm_num)
  refine ⟨M, fun k a b x y hk ha hb hx hy he => ?_⟩
  by_cases h22 : x = 2 ∧ y = 2
  · -- `b ^ 2 = a ^ 2 + k`: then `b = a + d` with `d ≥ 1` and `k = d (2 a + d) ≥ b`
    obtain ⟨rfl, rfl⟩ := h22
    have hab : a < b := by
      by_contra hc
      have : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left (not_lt.1 hc) 2
      omega
    obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    have hbk : a + d ≤ k := by nlinarith
    exact (Nat.pow_le_pow_left hbk 2).trans (Nat.le_add_left _ _)
  · have hax : a ^ x ≤ b ^ y := he ▸ Nat.le_add_right _ _
    -- `a ^ x = A g`, `k = B g`, `b ^ y = (A + B) g` with `A, B` coprime
    obtain ⟨g, A, B, hg0, hAB, hA, hB⟩ :=
      Nat.exists_coprime' (Nat.gcd_pos_of_pos_right (a ^ x) hk)
    have hA0 : 0 < A := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_mul] at hA; exact absurd hA (by positivity)
    have hB0 : 0 < B := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_mul] at hB; omega
    have hgk : g ≤ k := by rw [hB]; nlinarith
    have hNC : b ^ y = (A + B) * g := by rw [he, hA, hB]; ring
    -- abc for the coprime triple `A + B = A + B`
    have hC6 := hM A B (A + B) hA0 hB0 (by omega) (pairwise_of_coprime hAB rfl) rfl
    have hR := rad_le_of_dvd (by omega : 0 < a) (by omega : 0 < b) hk ⟨g, hA⟩ ⟨g, hB⟩ ⟨g, hNC⟩
    set R := (A * B * (A + B)).primeFactors.prod id
    set N := b ^ y with hN
    have hN6 : N ^ 6 < M * (a * b) ^ 7 * k ^ 13 :=
      calc N ^ 6 = (A + B) ^ 6 * g ^ 6 := by rw [hNC, mul_pow]
        _ < M * R ^ 7 * g ^ 6 := Nat.mul_lt_mul_of_pos_right hC6 (by positivity)
        _ ≤ M * (a * k * b) ^ 7 * k ^ 6 := by gcongr
        _ = M * (a * b) ^ 7 * k ^ 13 := by ring
    -- `(x, y) ≠ (2, 2)` gives `1/x + 1/y ≤ 5/6`, hence `(a b) ^ 6 ≤ N ^ 5`
    have hxy : 6 * (x + y) ≤ 5 * (x * y) := by
      rcases not_and_or.1 h22 with h3 | h3
      · have : 3 ≤ x := by omega
        nlinarith
      · have : 3 ≤ y := by omega
        nlinarith
    have hN1 : 0 < N := pow_pos (by omega) y
    have key : ((a * b) ^ 6) ^ (x * y) ≤ (N ^ 5) ^ (x * y) :=
      calc ((a * b) ^ 6) ^ (x * y) = (a ^ x) ^ (6 * y) * N ^ (6 * x) := by rw [hN]; ring
        _ ≤ N ^ (6 * y) * N ^ (6 * x) := Nat.mul_le_mul (Nat.pow_le_pow_left hax _) le_rfl
        _ = N ^ (6 * (x + y)) := by ring
        _ ≤ N ^ (5 * (x * y)) := Nat.pow_le_pow_right hN1 hxy
        _ = (N ^ 5) ^ (x * y) := by ring
    have hab6 : (a * b) ^ 6 ≤ N ^ 5 :=
      (Nat.pow_le_pow_iff_left (mul_ne_zero (by omega) (by omega))).1 key
    have h36 : N * N ^ 35 < (M ^ 6 * k ^ 78) * N ^ 35 :=
      calc N * N ^ 35 = (N ^ 6) ^ 6 := by ring
        _ < (M * (a * b) ^ 7 * k ^ 13) ^ 6 := Nat.pow_lt_pow_left hN6 (by norm_num)
        _ = (M ^ 6 * k ^ 78) * ((a * b) ^ 6) ^ 7 := by ring
        _ ≤ (M ^ 6 * k ^ 78) * (N ^ 5) ^ 7 := by gcongr
        _ = (M ^ 6 * k ^ 78) * N ^ 35 := by ring
    exact (Nat.lt_of_mul_lt_mul_right h36).le.trans (Nat.le_add_right _ _)

/-- **Pillai's conjecture, conditional on abc.**  For every `k ≥ 1` only finitely many
`(a, b, x, y)` with `a, b, x, y ≥ 2` satisfy `b ^ y = a ^ x + k`. -/
theorem pillai_finite_of_abc (h : AbcHyp) (k : ℕ) (hk : 0 < k) :
    {t : ℕ × ℕ × ℕ × ℕ | 2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧ 2 ≤ t.2.2.1 ∧ 2 ≤ t.2.2.2 ∧
      t.2.1 ^ t.2.2.2 = t.1 ^ t.2.2.1 + k}.Finite := by
  obtain ⟨M, hM⟩ := bound_of_abc h
  set T := M ^ 6 * k ^ 78 + k ^ 2
  refine ((Set.finite_Iic T).prod ((Set.finite_Iic T).prod
    ((Set.finite_Iic T).prod (Set.finite_Iic T)))).subset ?_
  rintro ⟨a, b, x, y⟩ ht
  simp only [Set.mem_ofPred_eq] at ht
  obtain ⟨ha, hb, hx, hy, he⟩ := ht
  have hN := hM k a b x y hk ha hb hx hy he
  have hax : a ^ x ≤ b ^ y := he ▸ Nat.le_add_right _ _
  have h1 : a ≤ a ^ x := Nat.le_self_pow (by omega) a
  have h2 : b ≤ b ^ y := Nat.le_self_pow (by omega) b
  have h3 : x < a ^ x := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left ha x)
  have h4 : y < b ^ y := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hb y)
  simp only [Set.mem_prod, Set.mem_Iic]
  omega

/-- `n` is a perfect power: `n = a ^ m` with base `a ≥ 2` and exponent `m ≥ 2`. -/
def IsPerfPow (n : ℕ) : Prop := ∃ a m : ℕ, 2 ≤ a ∧ 2 ≤ m ∧ a ^ m = n

/-- Corollary (conditional on abc): for every `k ≥ 1`, only finitely many perfect powers `n` have
`n + k` also a perfect power. -/
theorem perfPow_pairs_finite_of_abc (h : AbcHyp) (k : ℕ) (hk : 0 < k) :
    {n : ℕ | IsPerfPow n ∧ IsPerfPow (n + k)}.Finite := by
  refine ((pillai_finite_of_abc h k hk).image fun t => t.1 ^ t.2.2.1).subset ?_
  rintro n ⟨⟨a, x, ha, hx, rfl⟩, ⟨b, y, hb, hy, he⟩⟩
  exact ⟨(a, b, x, y), ⟨ha, hb, hx, hy, he⟩, rfl⟩

/-- Corollary (conditional on abc): the gaps between consecutive perfect powers tend to infinity.
For every `G`, only finitely many perfect powers `n` have another perfect power in `(n, n + G]`. -/
theorem perfPow_gaps_finite_of_abc (h : AbcHyp) (G : ℕ) :
    {n : ℕ | IsPerfPow n ∧ ∃ j, 0 < j ∧ j ≤ G ∧ IsPerfPow (n + j)}.Finite := by
  refine ((Set.finite_Icc 1 G).biUnion fun j hj => perfPow_pairs_finite_of_abc h j hj.1).subset ?_
  rintro n ⟨hn, j, hj0, hjG, hj⟩
  exact Set.mem_biUnion ⟨hj0, hjG⟩ ⟨hn, hj⟩

/-! ### Discharging the hypothesis with the library under test -/

/-- The radical of the library under test is literally the one used in `AbcHyp`. -/
example (n : ℕ) : OAI.NumberTheory.ABC.radical n = n.primeFactors.prod id := rfl

/-- `AbcHyp` holds, by OpenAI's machine-checked abc theorem. -/
theorem abcHyp : AbcHyp := by
  intro ε hε
  obtain ⟨K, hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul ε hε
  exact ⟨K, fun a b c ha hb hc hpair habc => hK a b c ha hb hc hpair habc⟩

/-- **Pillai's conjecture** (via OpenAI's abc): for every `k ≥ 1` only finitely many
`(a, b, x, y)` with `a, b, x, y ≥ 2` satisfy `b ^ y = a ^ x + k`. -/
theorem pillai_finite (k : ℕ) (hk : 0 < k) :
    {t : ℕ × ℕ × ℕ × ℕ | 2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧ 2 ≤ t.2.2.1 ∧ 2 ≤ t.2.2.2 ∧
      t.2.1 ^ t.2.2.2 = t.1 ^ t.2.2.1 + k}.Finite :=
  pillai_finite_of_abc abcHyp k hk

/-- For every `k ≥ 1`, only finitely many perfect powers `n` have `n + k` a perfect power
(via OpenAI's abc). -/
theorem perfPow_pairs_finite (k : ℕ) (hk : 0 < k) :
    {n : ℕ | IsPerfPow n ∧ IsPerfPow (n + k)}.Finite :=
  perfPow_pairs_finite_of_abc abcHyp k hk

/-- The gaps between consecutive perfect powers tend to infinity (via OpenAI's abc). -/
theorem perfPow_gaps_finite (G : ℕ) :
    {n : ℕ | IsPerfPow n ∧ ∃ j, 0 < j ∧ j ≤ G ∧ IsPerfPow (n + j)}.Finite :=
  perfPow_gaps_finite_of_abc abcHyp G

/-! ### Sanity checks: the sets are not empty -/

/-- `k = 1`: `3 ^ 2 = 2 ^ 3 + 1` (Catalan / Mihăilescu: the only solution). -/
example : ((2, 3, 3, 2) : ℕ × ℕ × ℕ × ℕ) ∈ {t : ℕ × ℕ × ℕ × ℕ | 2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧
    2 ≤ t.2.2.1 ∧ 2 ≤ t.2.2.2 ∧ t.2.1 ^ t.2.2.2 = t.1 ^ t.2.2.1 + 1} := by decide

/-- `k = 7`: `2 ^ 4 = 3 ^ 2 + 7`. -/
example : ((3, 2, 2, 4) : ℕ × ℕ × ℕ × ℕ) ∈ {t : ℕ × ℕ × ℕ × ℕ | 2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧
    2 ≤ t.2.2.1 ∧ 2 ≤ t.2.2.2 ∧ t.2.1 ^ t.2.2.2 = t.1 ^ t.2.2.1 + 7} := by decide

/-- `k = 7`: `2 ^ 15 = 181 ^ 2 + 7` (the largest Ramanujan–Nagell solution). -/
example : ((181, 2, 2, 15) : ℕ × ℕ × ℕ × ℕ) ∈ {t : ℕ × ℕ × ℕ × ℕ | 2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧
    2 ≤ t.2.2.1 ∧ 2 ≤ t.2.2.2 ∧ t.2.1 ^ t.2.2.2 = t.1 ^ t.2.2.1 + 7} := by decide

/-- `(2, 2, 2, 2)` is not a solution for `k = 1` (the predicate is not trivial). -/
example : ((2, 2, 2, 2) : ℕ × ℕ × ℕ × ℕ) ∉ {t : ℕ × ℕ × ℕ × ℕ | 2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧
    2 ≤ t.2.2.1 ∧ 2 ≤ t.2.2.2 ∧ t.2.1 ^ t.2.2.2 = t.1 ^ t.2.2.1 + 1} := by decide

/-- `8 = 2 ^ 3` and `9 = 3 ^ 2` are perfect powers differing by `1`. -/
example : 8 ∈ {n : ℕ | IsPerfPow n ∧ IsPerfPow (n + 1)} :=
  ⟨⟨2, 3, le_rfl, by norm_num, by norm_num⟩, ⟨3, 2, by norm_num, le_rfl, by norm_num⟩⟩

/-- `25 = 5 ^ 2` and `27 = 3 ^ 3` are perfect powers at distance `2 ≤ G` for `G = 2`. -/
example : 25 ∈ {n : ℕ | IsPerfPow n ∧ ∃ j, 0 < j ∧ j ≤ 2 ∧ IsPerfPow (n + j)} :=
  ⟨⟨5, 2, by norm_num, le_rfl, by norm_num⟩, 2, by norm_num, le_rfl,
    ⟨3, 3, by norm_num, by norm_num, by norm_num⟩⟩

end G9Derived.PillaiEq

/-! ### Axiom pins -/

/-- info: 'G9Derived.PillaiEq.pillai_finite_of_abc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.PillaiEq.pillai_finite_of_abc

/-- info: 'G9Derived.PillaiEq.perfPow_pairs_finite_of_abc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.PillaiEq.perfPow_pairs_finite_of_abc

/-- info: 'G9Derived.PillaiEq.perfPow_gaps_finite_of_abc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.PillaiEq.perfPow_gaps_finite_of_abc

/-- info: 'G9Derived.PillaiEq.abcHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.PillaiEq.abcHyp

/-- info: 'G9Derived.PillaiEq.pillai_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.PillaiEq.pillai_finite

/-- info: 'G9Derived.PillaiEq.perfPow_pairs_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.PillaiEq.perfPow_pairs_finite

/-- info: 'G9Derived.PillaiEq.perfPow_gaps_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.PillaiEq.perfPow_gaps_finite
