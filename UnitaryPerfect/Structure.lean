module

public import UnitaryPerfect.Product
public import UnitaryPerfect.Examples

/-!
# Structural constraints on unitary perfect numbers

Here `ω(n)` is `n.primeFactors.card` and `v₂(n)` is `n.factorization 2`.
-/

@[expose] public section

namespace Erdos1052

theorem not_isUnitaryPerfect_one : ¬ IsUnitaryPerfect 1 := by
  rw [isUnitaryPerfect_iff_sigmaStar, sigmaStar_one]
  omega

/-- No prime power, including `p ^ 0 = 1`, is unitary perfect. -/
theorem not_isUnitaryPerfect_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ¬ IsUnitaryPerfect (p ^ a) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using not_isUnitaryPerfect_one
  · rw [isUnitaryPerfect_iff_sigmaStar, sigmaStar_prime_pow hp ha]
    have : 1 < p ^ a := Nat.one_lt_pow ha.ne' hp.one_lt
    omega

/-- The two-block equation has product `6`; it is equivalent to `(A - 1)(B - 1) = 2`. -/
theorem two_block_mul_eq_six {A B : ℕ} (hA : 2 ≤ A) (hB : 2 ≤ B)
    (h : (1 + A) * (1 + B) = 2 * (A * B)) : A * B = 6 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hA
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hB
  have h' : a * b + a + b = 1 := by nlinarith
  nlinarith

/-- A solution of the block-product equation with at most two blocks has product `6`. -/
theorem prod_eq_six_of_card_le_two {S : Finset ℕ} {A : ℕ → ℕ} (hA : ∀ p ∈ S, 2 ≤ A p)
    (h : ∏ p ∈ S, (1 + A p) = 2 * ∏ p ∈ S, A p) (hS : S.card ≤ 2) : ∏ p ∈ S, A p = 6 := by
  obtain h0 | h1 | h2 : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  · rw [Finset.card_eq_zero] at h0
    subst h0
    simp at h
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h1
    have := hA p (by simp)
    simp at h
    omega
  · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 h2
    rw [Finset.prod_pair hpq] at h ⊢
    rw [Finset.prod_pair hpq] at h
    exact two_block_mul_eq_six (hA p (by simp)) (hA q (by simp)) h

theorem two_le_block {n p : ℕ} (hp : p ∈ n.primeFactors) : 2 ≤ p ^ n.factorization p := by
  obtain ⟨hp, hd, hn⟩ := Nat.mem_primeFactors.1 hp
  exact Nat.one_lt_pow (hp.factorization_pos_of_dvd hn hd).ne' hp.one_lt

/-- A unitary perfect number with at most two distinct prime factors equals `6`. -/
theorem IsUnitaryPerfect.eq_six_of_card_primeFactors_le_two {n : ℕ} (h : IsUnitaryPerfect n)
    (hw : n.primeFactors.card ≤ 2) : n = 6 := by
  have h6 := prod_eq_six_of_card_le_two (fun p hp => two_le_block hp)
    ((isUnitaryPerfect_iff_prod h.2).1 h) hw
  rwa [prod_blocks_eq_self h.2] at h6

theorem isUnitaryPerfect_and_card_le_two_iff {n : ℕ} :
    IsUnitaryPerfect n ∧ n.primeFactors.card ≤ 2 ↔ n = 6 := by
  constructor
  · rintro ⟨h, hw⟩
    exact h.eq_six_of_card_primeFactors_le_two hw
  · rintro rfl
    refine ⟨isUnitaryPerfect_6, ?_⟩
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    decide

theorem two_dvd_one_add_block {n p : ℕ} (hp : p ∈ n.primeFactors.erase 2) :
    2 ∣ 1 + p ^ n.factorization p := by
  obtain ⟨h2, hp⟩ := Finset.mem_erase.1 hp
  have hodd : Odd p := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two h2
  exact (odd_one.add_odd hodd.pow).two_dvd

theorem two_pow_card_dvd_prod {S : Finset ℕ} {F : ℕ → ℕ} (h : ∀ p ∈ S, 2 ∣ F p) :
    2 ^ S.card ∣ ∏ p ∈ S, F p := by
  rw [← Finset.prod_const]
  exact Finset.prod_dvd_prod_of_dvd _ _ h

/-- Each odd prime factor of `n` contributes a factor `2` to `σ*(n)`. -/
theorem two_pow_card_erase_two_dvd_sigmaStar {n : ℕ} (hn : 0 < n) :
    2 ^ (n.primeFactors.erase 2).card ∣ sigmaStar n := by
  rw [sigmaStar_eq_prod hn]
  exact (two_pow_card_dvd_prod fun p hp => two_dvd_one_add_block hp).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _))

theorem IsUnitaryPerfect.two_pow_dvd {n : ℕ} (h : IsUnitaryPerfect n) :
    2 ^ (n.primeFactors.card - 1) ∣ 2 * n := by
  rw [← (isUnitaryPerfect_iff_sigmaStar.1 h).2]
  exact (pow_dvd_pow 2 Finset.pred_card_le_card_erase).trans
    (two_pow_card_erase_two_dvd_sigmaStar h.2)

/-- Every unitary perfect number is even. -/
theorem IsUnitaryPerfect.even {n : ℕ} (h : IsUnitaryPerfect n) : Even n := by
  by_contra hodd
  have h2 : ¬ 2 ∣ n := fun hd => hodd (even_iff_two_dvd.2 hd)
  have hw : 3 ≤ n.primeFactors.card := by
    by_contra hlt
    have := h.eq_six_of_card_primeFactors_le_two (by omega)
    subst this
    exact h2 (by norm_num)
  have h4 : 2 ^ 2 ∣ 2 * n := (pow_dvd_pow 2 (by omega)).trans h.two_pow_dvd
  exact h2 (by omega)

theorem not_isUnitaryPerfect_of_odd {n : ℕ} (hn : Odd n) : ¬ IsUnitaryPerfect n :=
  fun h => Nat.not_even_iff_odd.2 hn h.even

/-- The number of distinct prime factors is at most `v₂(n) + 2`. -/
theorem IsUnitaryPerfect.card_primeFactors_le {n : ℕ} (h : IsUnitaryPerfect n) :
    n.primeFactors.card ≤ n.factorization 2 + 2 := by
  have h2n : 2 * n ≠ 0 := by have := h.2; omega
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization h2n).1 h.two_pow_dvd
  rw [Nat.factorization_mul two_ne_zero h.2.ne', add_apply,
    Nat.prime_two.factorization_self] at hle
  omega

/-- Exact 2-adic balance: the valuations of `1 + p ^ a` over the odd blocks sum to
`v₂(n) + 1`. -/
theorem IsUnitaryPerfect.sum_factorization_two_eq {n : ℕ} (h : IsUnitaryPerfect n) :
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by
  have hmem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.2 ⟨Nat.prime_two, h.even.two_dvd, h.2.ne'⟩
  have ha : n.factorization 2 ≠ 0 :=
    (Nat.prime_two.factorization_pos_of_dvd h.2.ne' h.even.two_dvd).ne'
  have hodd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    have := dvd_pow_self 2 ha
    omega
  have hs := (isUnitaryPerfect_iff_sigmaStar.1 h).2
  rw [sigmaStar_eq_prod h.2] at hs
  have hf : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      (2 * n).factorization 2 := by rw [hs]
  rw [Nat.factorization_prod_apply (fun p _ => by positivity),
    ← Finset.add_sum_erase _ _ hmem, Nat.factorization_eq_zero_of_not_dvd hodd,
    Nat.factorization_mul two_ne_zero h.2.ne', add_apply,
    Nat.prime_two.factorization_self] at hf
  omega

/-- Valuation budget: if a product of positive numbers divides `M > 0`, then the
`q`-adic valuations of any subfamily sum to at most `v_q(M)`. No primality of `q` is needed. -/
theorem sum_factorization_le_of_prod_dvd {ι : Type*} {s t : Finset ι} {f : ι → ℕ} {q M : ℕ}
    (ht : t ⊆ s) (hf : ∀ i ∈ s, 0 < f i) (hM : 0 < M) (hd : (∏ i ∈ s, f i) ∣ M) :
    ∑ i ∈ t, (f i).factorization q ≤ M.factorization q :=
  calc ∑ i ∈ t, (f i).factorization q ≤ ∑ i ∈ s, (f i).factorization q :=
        Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => Nat.zero_le _)
    _ = (∏ i ∈ s, f i).factorization q :=
        (Nat.factorization_prod_apply (fun i hi => (hf i hi).ne')).symm
    _ ≤ M.factorization q :=
        ((Nat.factorization_le_iff_dvd (Finset.prod_pos hf).ne' hM.ne').2 hd) q

/-- Exact `q`-adic balance for every `q`: over all blocks, `∑ v_q(1 + p^a) = v_q(n) + [q = 2]`. -/
theorem IsUnitaryPerfect.sum_factorization_eq {n : ℕ} (h : IsUnitaryPerfect n) (q : ℕ) :
    ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization q =
      n.factorization q + if q = 2 then 1 else 0 := by
  have hs := (isUnitaryPerfect_iff_sigmaStar.1 h).2
  rw [sigmaStar_eq_prod h.2] at hs
  rw [← Nat.factorization_prod_apply (fun p _ => by positivity), hs,
    Nat.factorization_mul two_ne_zero h.2.ne', add_apply, Nat.prime_two.factorization,
    Finsupp.single_apply]
  split_ifs <;> omega

/-- For any set of blocks of a unitary perfect `n`, `∑ v_q(1 + p^a) ≤ v_q(n) + [q = 2]`. -/
theorem IsUnitaryPerfect.sum_factorization_le {n : ℕ} (h : IsUnitaryPerfect n) {t : Finset ℕ}
    (ht : t ⊆ n.primeFactors) (q : ℕ) :
    ∑ p ∈ t, (1 + p ^ n.factorization p).factorization q ≤
      n.factorization q + if q = 2 then 1 else 0 := by
  have hs := (isUnitaryPerfect_iff_sigmaStar.1 h).2
  rw [sigmaStar_eq_prod h.2] at hs
  have hb := sum_factorization_le_of_prod_dvd (f := fun p => 1 + p ^ n.factorization p) (q := q)
    ht (fun p _ => by positivity) (by have := h.2; omega) (dvd_of_eq hs)
  rw [Nat.factorization_mul two_ne_zero h.2.ne', add_apply, Nat.prime_two.factorization,
    Finsupp.single_apply] at hb
  split_ifs at hb ⊢ <;> omega

/-- Every odd prime dividing some `1 + p^a` (with `p^a` a block of `n`) divides `n`. -/
theorem IsUnitaryPerfect.dvd_of_dvd_one_add_block {n p q : ℕ} (h : IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqd : q ∣ 1 + p ^ n.factorization p) : q ∣ n := by
  have hs := (isUnitaryPerfect_iff_sigmaStar.1 h).2
  rw [sigmaStar_eq_prod h.2] at hs
  have h1 : q ∣ 2 * n := by
    rw [← hs]
    exact hqd.trans (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hp)
  rcases hq.dvd_mul.1 h1 with h2 | h2
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h2) hq2
  · exact h2

end Erdos1052
