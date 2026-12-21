/-
Written by the checking session (not part of the repository under test).

Non-Wieferich primes under abc: there are infinitely many primes `p` with
`2 ^ (p - 1) ≢ 1 (mod p ^ 2)`, i.e. `¬ p ^ 2 ∣ 2 ^ (p - 1) - 1` (non-Wieferich primes to base 2).

Status (RECALLED, not re-checked here): open unconditionally.  Only two Wieferich primes are known,
1093 and 3511, so almost all primes are believed to be non-Wieferich, but it is not known
unconditionally that infinitely many are.  J. H. Silverman, "Wieferich's criterion and the
abc-conjecture", J. Number Theory 30 (1988), 226–237, proved that abc implies infinitely many
non-Wieferich primes to any base `a ≥ 2` (in fact `≫ log x` of them below `x`).

Structure (self-contained; `AbcHyp` is re-declared here, identical to `Check/Derived/Brocard.lean`):
* `AbcHyp` is the abc statement with Mathlib notions only (radical = `primeFactors.prod id`), so
  `nonWieferich_infinite_of_abc` depends on nothing from the library under test.
* `abcHyp` derives `AbcHyp` from `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`.
* `nonWieferich_infinite := nonWieferich_infinite_of_abc abcHyp`.

Proof:
1. (`rad_sq_dvd_of_powerful`) If `n` is powerful then `rad(n) ^ 2 ∣ n`.
2. (`not_powerful_of_abc`) abc for `1 + (2 ^ ℓ - 1) = 2 ^ ℓ` with `ε = 1/2`, squared
   (`abc_nat`): `c ^ 2 < M rad ^ 3` with `c = 2 ^ ℓ`.  If `2 ^ ℓ - 1` were powerful then
   `rad ^ 2 ≤ (2 rad(2 ^ ℓ - 1)) ^ 2 ≤ 4 c`, so `c ^ 4 < M ^ 2 (4 c) ^ 3` and `ℓ < c < 64 M ^ 2`.
   Hence for `ℓ ≥ 64 M ^ 2` some prime `p` divides `2 ^ ℓ - 1` exactly once.
3. (`nonWieferich_of_exact_dvd`) Let `ℓ` be prime and `p ∥ 2 ^ ℓ - 1`.  Then `p` is odd, the order
   of `2` in `ZMod p` is `ℓ` (it divides the prime `ℓ` and `2 ≠ 1`), so `ℓ ∣ p - 1`, say
   `p - 1 = ℓ m` with `0 < m < p`, and `p > ℓ`.  Lifting the exponent
   (`padicValNat.pow_sub_pow`, `x = 2 ^ ℓ`, `y = 1`, exponent `m`) gives
   `v_p(2 ^ (p - 1) - 1) = v_p(2 ^ ℓ - 1) + v_p(m) = 1 + 0`, so `p ^ 2 ∤ 2 ^ (p - 1) - 1`.
4. Taking primes `ℓ` beyond any bound gives non-Wieferich primes `p > ℓ` beyond any bound.
-/
import Mathlib
import OAI.NumberTheory.ABC.Main

namespace G9Derived.NonWieferichPrimes

/-- The abc conjecture (form `abc.variants.lt_constant_mul`), stated with Mathlib notions only:
for every `ε > 0` there is `K` such that every pairwise coprime triple of positive integers with
`a + b = c` satisfies `c < K * rad(abc) ^ (1 + ε)`, where `rad(n) = n.primeFactors.prod id`. -/
def AbcHyp : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)

/-- `n` is powerful (squarefull): positive, and `p ∣ n → p ^ 2 ∣ n` for every prime `p`. -/
def Powerful (n : ℕ) : Prop := 0 < n ∧ ∀ p, p.Prime → p ∣ n → p ^ 2 ∣ n

/-! ### abc in integer form, and radical bounds (Mathlib only) -/

lemma rad_mul_le {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x * y).primeFactors.prod id ≤ x.primeFactors.prod id * y.primeFactors.prod id := by
  rw [Nat.primeFactors_mul hx hy, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

/-- For a powerful number, the square of the radical divides it. -/
lemma rad_sq_dvd_of_powerful {x : ℕ} (hx : Powerful x) : (x.primeFactors.prod id) ^ 2 ∣ x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  rw [← Finset.prod_pow]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hx0]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  exact pow_dvd_pow p ((hpp.pow_dvd_iff_le_factorization hx0).1
    (hx.2 p hpp (Nat.dvd_of_mem_primeFactors hp)))

lemma rad_sq_le_of_powerful {x : ℕ} (hx : Powerful x) : (x.primeFactors.prod id) ^ 2 ≤ x :=
  Nat.le_of_dvd hx.1 (rad_sq_dvd_of_powerful hx)

/-- `rad(2 ^ ℓ) = 2` for `ℓ ≠ 0`. -/
lemma rad_two_pow {ℓ : ℕ} (hℓ : ℓ ≠ 0) : (2 ^ ℓ).primeFactors.prod id = 2 := by
  rw [Nat.primeFactors_pow _ hℓ, Nat.prime_two.primeFactors]
  rfl

lemma pairwise_coprime_one {b c : ℕ} (hbc : Nat.Coprime b c) :
    ({1, b, c} : Set ℕ).Pairwise Nat.Coprime := by
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | exact Nat.coprime_one_left _
    | exact Nat.coprime_one_right _
    | assumption
    | exact hbc.symm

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

/-! ### Non-Wieferich primes from abc (Mathlib only) -/

/-- Under abc, `2 ^ ℓ - 1` is not powerful once `ℓ` is large. -/
lemma not_powerful_of_abc (h : AbcHyp) :
    ∃ L : ℕ, ∀ ℓ : ℕ, L ≤ ℓ → 0 < ℓ → ¬ Powerful (2 ^ ℓ - 1) := by
  obtain ⟨M, hM⟩ := abc_nat h 2 (by norm_num)
  refine ⟨64 * M ^ 2, fun ℓ hL hℓ hpow => ?_⟩
  have h2 : 1 < 2 ^ ℓ := Nat.one_lt_two_pow hℓ.ne'
  have hℓc : ℓ < 2 ^ ℓ := Nat.lt_two_pow_self
  set b := 2 ^ ℓ - 1 with hb
  have hc : b + 1 = 2 ^ ℓ := by omega
  have hb0 : 0 < b := by omega
  have hcop : Nat.Coprime b (b + 1) := by simp
  -- abc for the triple `1 + (2 ^ ℓ - 1) = 2 ^ ℓ`
  have habc := hM 1 b (b + 1) one_pos hb0 (by omega) (pairwise_coprime_one hcop) (by ring)
  set R := (1 * b * (b + 1)).primeFactors.prod id with hR
  have hRle : R ≤ b.primeFactors.prod id * 2 := by
    rw [hR, one_mul]
    calc (b * (b + 1)).primeFactors.prod id
        ≤ b.primeFactors.prod id * (b + 1).primeFactors.prod id :=
          rad_mul_le hb0.ne' (by omega)
      _ = b.primeFactors.prod id * 2 := by rw [hc, rad_two_pow hℓ.ne']
  set c := b + 1 with hcdef
  have hR2 : R ^ 2 ≤ 4 * c := by
    calc R ^ 2 ≤ (b.primeFactors.prod id * 2) ^ 2 := Nat.pow_le_pow_left hRle 2
      _ = 4 * (b.primeFactors.prod id) ^ 2 := by ring
      _ ≤ 4 * b := Nat.mul_le_mul_left 4 (rad_sq_le_of_powerful hpow)
      _ ≤ 4 * c := by omega
  have h4 : c * c ^ 3 < (64 * M ^ 2) * c ^ 3 :=
    calc c * c ^ 3 = (c ^ 2) ^ 2 := by ring
      _ < (M * R ^ 3) ^ 2 := Nat.pow_lt_pow_left habc (by norm_num)
      _ = M ^ 2 * (R ^ 2) ^ 3 := by ring
      _ ≤ M ^ 2 * (4 * c) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR2 3)
      _ = (64 * M ^ 2) * c ^ 3 := by ring
  have h5 : c < 64 * M ^ 2 := Nat.lt_of_mul_lt_mul_right h4
  omega

/-- A prime `p` dividing `2 ^ ℓ - 1` exactly once (`ℓ` prime) is a non-Wieferich prime, and
`ℓ < p`. -/
lemma nonWieferich_of_exact_dvd {ℓ p : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime)
    (hdvd : p ∣ 2 ^ ℓ - 1) (hndvd : ¬ p ^ 2 ∣ 2 ^ ℓ - 1) :
    ℓ < p ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  have := Fact.mk hp
  have := Fact.mk hℓ
  have h1 : 1 < 2 ^ ℓ := Nat.one_lt_two_pow hℓ.ne_zero
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2 ^ ℓ := dvd_pow_self 2 hℓ.ne_zero
    omega
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hp2' : ¬ p ∣ 2 ^ ℓ := fun hd =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hd))
  -- the multiplicative order of `2` modulo `p` is `ℓ`, so `ℓ ∣ p - 1`
  have hpow : (2 : ZMod p) ^ ℓ = 1 := by
    have h0 : ((2 ^ ℓ - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    rw [Nat.cast_sub h1.le] at h0
    push_cast at h0
    exact sub_eq_zero.1 h0
  have hne1 : (2 : ZMod p) ≠ 1 := by
    intro h21
    have : (1 : ZMod p) = 0 := by linear_combination h21
    exact one_ne_zero this
  have hne0 : (2 : ZMod p) ≠ 0 := by
    intro h20
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h20
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
      ((ZMod.natCast_eq_zero_iff _ _).1 this))
  have hord : orderOf (2 : ZMod p) = ℓ := orderOf_eq_prime hpow hne1
  obtain ⟨m, hm⟩ : ℓ ∣ p - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hne0
  have hp1 := hp.two_le
  have hm0 : m ≠ 0 := by rintro rfl; omega
  have hℓm : ℓ ≤ ℓ * m := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm0)
  have hmℓ : m ≤ ℓ * m := Nat.le_mul_of_pos_left _ hℓ.pos
  have hpm : ¬ p ∣ m := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm0) (by omega)
  refine ⟨by omega, fun hW => ?_⟩
  -- lifting the exponent: `v_p(2 ^ (p - 1) - 1) = v_p(2 ^ ℓ - 1) + v_p(m) = 1 + 0`
  have hlte := padicValNat.pow_sub_pow hodd (x := 2 ^ ℓ) (y := 1) h1 hdvd hp2' hm0
  rw [one_pow, ← pow_mul, ← hm, padicValNat.eq_zero_of_not_dvd hpm, add_zero] at hlte
  have hne : 2 ^ ℓ - 1 ≠ 0 := by omega
  have a1 : 1 ≤ padicValNat p (2 ^ ℓ - 1) :=
    (padicValNat_dvd_iff_le hne).1 (by rwa [pow_one])
  have a2 : ¬ 2 ≤ padicValNat p (2 ^ ℓ - 1) := fun h2 => hndvd ((padicValNat_dvd_iff_le hne).2 h2)
  have hne' : 2 ^ (p - 1) - 1 ≠ 0 := by
    have : 1 < 2 ^ (p - 1) := Nat.one_lt_two_pow (by omega)
    omega
  have a3 := (padicValNat_dvd_iff_le hne').1 hW
  omega

/-- **Infinitely many non-Wieferich primes (base 2), conditional on abc** (Silverman 1988). -/
theorem nonWieferich_infinite_of_abc (h : AbcHyp) :
    {p : ℕ | p.Prime ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1}.Infinite := by
  obtain ⟨L, hL⟩ := not_powerful_of_abc h
  refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => ?_
  obtain ⟨ℓ, hℓle, hℓ⟩ := Nat.exists_infinite_primes (L + B)
  have hnp := hL ℓ (by omega) hℓ.pos
  have h0 : 0 < 2 ^ ℓ - 1 := by have := Nat.one_lt_two_pow hℓ.ne_zero; omega
  -- `2 ^ ℓ - 1` is not powerful: some prime divides it exactly once
  obtain ⟨p, hp, hdvd, hndvd⟩ : ∃ p, p.Prime ∧ p ∣ 2 ^ ℓ - 1 ∧ ¬ p ^ 2 ∣ 2 ^ ℓ - 1 := by
    by_contra hcon
    exact hnp ⟨h0, fun p hp hd => by_contra fun hnd => hcon ⟨p, hp, hd, hnd⟩⟩
  obtain ⟨hlt, hW⟩ := nonWieferich_of_exact_dvd hℓ hp hdvd hndvd
  have := hB ⟨hp, hW⟩
  omega

/-! ### Discharging the hypothesis with the library under test -/

/-- The radical of the library under test is literally the one used in `AbcHyp`. -/
example (n : ℕ) : OAI.NumberTheory.ABC.radical n = n.primeFactors.prod id := rfl

/-- `AbcHyp` holds, by OpenAI's machine-checked abc theorem. -/
theorem abcHyp : AbcHyp := by
  intro ε hε
  obtain ⟨K, hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul ε hε
  exact ⟨K, fun a b c ha hb hc hpair habc => hK a b c ha hb hc hpair habc⟩

/-- **There are infinitely many non-Wieferich primes (base 2)** (via OpenAI's abc). -/
theorem nonWieferich_infinite :
    {p : ℕ | p.Prime ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1}.Infinite :=
  nonWieferich_infinite_of_abc abcHyp

/-! ### Sanity checks on the set -/

/-- `3` is non-Wieferich: `2 ^ 2 - 1 = 3` is not divisible by `9`. -/
example : 3 ∈ {p : ℕ | p.Prime ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1} := ⟨Nat.prime_three, by decide⟩

/-- `5` is non-Wieferich: `2 ^ 4 - 1 = 15` is not divisible by `25`. -/
example : 5 ∈ {p : ℕ | p.Prime ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1} := ⟨Nat.prime_five, by decide⟩

/-- The Wieferich primes `1093` and `3511` are not in the set: `p ^ 2 ∣ 2 ^ (p - 1) - 1`.
Checked by kernel evaluation (`decide +kernel`: the kernel's GMP-accelerated `Nat` arithmetic, no
compiled code). -/
example : 1093 ∉ {p : ℕ | p.Prime ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1} :=
  fun h => h.2 (by decide +kernel)

example : 3511 ∉ {p : ℕ | p.Prime ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1} :=
  fun h => h.2 (by decide +kernel)

/-- `4` is not in the set (not prime), although `16 ∤ 2 ^ 3 - 1`. -/
example : 4 ∉ {p : ℕ | p.Prime ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1} :=
  fun h => absurd h.1 (by decide)

end G9Derived.NonWieferichPrimes

/-! ### Axiom pins -/

/-- info: 'G9Derived.NonWieferichPrimes.nonWieferich_infinite_of_abc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.NonWieferichPrimes.nonWieferich_infinite_of_abc

/-- info: 'G9Derived.NonWieferichPrimes.abcHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.NonWieferichPrimes.abcHyp

/-- info: 'G9Derived.NonWieferichPrimes.nonWieferich_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G9Derived.NonWieferichPrimes.nonWieferich_infinite
