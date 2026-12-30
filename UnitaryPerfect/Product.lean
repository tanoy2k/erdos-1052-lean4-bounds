module

public import UnitaryPerfect.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.Induction

/-!
# From unitary divisors to the Euler product

The recurrence `sigmaStar_prime_pow_mul` peels one maximal prime power off `n`. Iterating it
gives the Euler product `sigmaStar_eq_prod`.
-/

@[expose] public section

namespace Erdos1052

/-- A prime power dividing a product of coprime numbers divides one of the factors. -/
theorem prime_pow_dvd_or_of_coprime {p a d e : ℕ} (hp : p.Prime) (hde : d.Coprime e)
    (h : p ^ a ∣ d * e) : p ^ a ∣ d ∨ p ^ a ∣ e := by
  by_cases hd : p ∣ d
  · have hpe : ¬ p ∣ e := fun he => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hde hd he)
    exact Or.inl (((hp.coprime_iff_not_dvd.2 hpe).pow_left a).dvd_of_dvd_mul_right h)
  · exact Or.inr (((hp.coprime_iff_not_dvd.2 hd).pow_left a).dvd_of_dvd_mul_left h)

/-- The unitary divisors of `p ^ a * m` are those of `m` and their multiples by `p ^ a`. -/
theorem unitaryDivisors_prime_pow_mul {p a m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hc : (p ^ a).Coprime m) :
    unitaryDivisors (p ^ a * m) =
      unitaryDivisors m ∪ (unitaryDivisors m).image (fun d => p ^ a * d) := by
  have hq : 0 < p ^ a := pow_pos hp.pos a
  ext d
  simp only [Finset.mem_union, Finset.mem_image, mem_unitaryDivisors_iff_exists hm,
    mem_unitaryDivisors_iff_exists (Nat.mul_pos hq hm)]
  constructor
  · rintro ⟨e, he, hde⟩
    rcases prime_pow_dvd_or_of_coprime hp hde (he.symm ▸ dvd_mul_right (p ^ a) m) with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · right
      refine ⟨r, ⟨e, ?_, hde.coprime_dvd_left (dvd_mul_left _ _)⟩, rfl⟩
      exact Nat.eq_of_mul_eq_mul_left hq (by rw [← he, mul_assoc])
    · left
      refine ⟨r, ?_, hde.coprime_dvd_right (dvd_mul_left _ _)⟩
      exact Nat.eq_of_mul_eq_mul_left hq (by rw [← he, mul_left_comm])
  · rintro (⟨e, rfl, hde⟩ | ⟨r, ⟨e, rfl, hde⟩, rfl⟩)
    · exact ⟨p ^ a * e, by ring,
        Nat.Coprime.mul_right (hc.coprime_dvd_right (dvd_mul_right _ _)).symm hde⟩
    · exact ⟨e, by ring,
        Nat.Coprime.mul_left (hc.coprime_dvd_right (dvd_mul_left _ _)) hde⟩

/-- Peeling one prime-power block: `σ*(p ^ a * m) = (1 + p ^ a) σ*(m)`. -/
theorem sigmaStar_prime_pow_mul {p a m : ℕ} (hp : p.Prime) (ha : 0 < a) (hm : 0 < m)
    (hc : (p ^ a).Coprime m) :
    sigmaStar (p ^ a * m) = (1 + p ^ a) * sigmaStar m := by
  have hq : 1 < p ^ a := Nat.one_lt_pow ha.ne' hp.one_lt
  have hdisj : Disjoint (unitaryDivisors m)
      ((unitaryDivisors m).image (fun d => p ^ a * d)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hx'
    have h : p ^ a ∣ m := (dvd_mul_right _ _).trans ((mem_unitaryDivisors hm).1 hx).1
    exact hq.ne' (Nat.eq_one_of_dvd_coprimes hc dvd_rfl h)
  rw [sigmaStar, unitaryDivisors_prime_pow_mul hp hm hc, Finset.sum_union hdisj,
    Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left (by omega) h),
    ← Finset.mul_sum, sigmaStar]
  ring

theorem sigmaStar_one : sigmaStar 1 = 1 := by
  simp [sigmaStar, unitaryDivisors, Finset.filter_singleton]

theorem sigmaStar_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    sigmaStar (p ^ a) = 1 + p ^ a := by
  simpa [sigmaStar_one] using
    sigmaStar_prime_pow_mul hp ha Nat.one_pos (Nat.coprime_one_right (p ^ a))

theorem sigmaStar_prime {p : ℕ} (hp : p.Prime) : sigmaStar p = 1 + p := by
  simpa using sigmaStar_prime_pow hp Nat.one_pos

/-- The Euler product for the sum of unitary divisors. -/
theorem sigmaStar_eq_prod {n : ℕ} (hn : 0 < n) :
    sigmaStar n = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge 1 n with h1 | h1
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1.ne'
      have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpn, hn.ne'⟩
      have ha : 0 < n.factorization p := hp.factorization_pos_of_dvd hn.ne' hpn
      have hmpos : 0 < n / p ^ n.factorization p := Nat.ordCompl_pos p hn.ne'
      have hlt : n / p ^ n.factorization p < n :=
        Nat.div_lt_self hn (Nat.one_lt_pow ha.ne' hp.one_lt)
      have hcop : (p ^ n.factorization p).Coprime (n / p ^ n.factorization p) :=
        (Nat.coprime_ordCompl hp hn.ne').pow_left _
      have hfac := Nat.factorization_ordCompl n p
      have hpf : (n / p ^ n.factorization p).primeFactors = n.primeFactors.erase p := by
        rw [← Nat.support_factorization, hfac, Finsupp.support_erase, Nat.support_factorization]
      calc sigmaStar n
          = sigmaStar (p ^ n.factorization p * (n / p ^ n.factorization p)) := by
            rw [Nat.ordProj_mul_ordCompl_eq_self]
        _ = (1 + p ^ n.factorization p) * sigmaStar (n / p ^ n.factorization p) :=
            sigmaStar_prime_pow_mul hp ha hmpos hcop
        _ = (1 + p ^ n.factorization p) *
              ∏ q ∈ n.primeFactors.erase p, (1 + q ^ n.factorization q) := by
            rw [ih _ hlt hmpos, hpf]
            congr 1
            refine Finset.prod_congr rfl fun q hq => ?_
            rw [hfac, Finsupp.erase_ne (Finset.ne_of_mem_erase hq)]
        _ = _ := Finset.mul_prod_erase _ (fun q => 1 + q ^ n.factorization q) hmem
    · obtain rfl : n = 1 := by omega
      simp [sigmaStar_one]

/-- Reconstruction of `n` from its maximal prime-power blocks. -/
theorem prod_blocks_eq_self {n : ℕ} (hn : 0 < n) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  Nat.prod_factorization_pow_eq_self hn.ne'

/-- Unitary perfection as an identity between products over prime-power blocks. -/
theorem isUnitaryPerfect_iff_prod {n : ℕ} (hn : 0 < n) :
    IsUnitaryPerfect n ↔
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
        2 * ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
  rw [isUnitaryPerfect_iff_sigmaStar, sigmaStar_eq_prod hn, prod_blocks_eq_self hn]
  exact and_iff_right hn

end Erdos1052
