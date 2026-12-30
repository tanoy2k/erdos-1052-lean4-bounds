# Audit bridge

**Scope.** Partial structural results. The finiteness question of Erdős Problem 1052 remains
open, and no improvement on a published bound is claimed.

**Definitions.** `properUnitaryDivisors` and `IsUnitaryPerfect` are verbatim copies from
Formal Conjectures. `sigmaStar n` is a sum over the filtered set `n.divisors`; the Euler product
is a theorem, not a definition. `IsUnitaryPerfect n` includes `0 < n`, so theorems assuming it
need no separate positivity hypothesis. Below, `ω(n)` is `n.primeFactors.card`, `v₂(n)` is
`n.factorization 2`, and all names are in namespace `Erdos1052`.

| Theorem | Statement | Hypotheses | Depends on |
|---|---|---|---|
| `mem_unitaryDivisors_iff_exists` | `d` is a unitary divisor iff `d*e = n` for some `e` coprime to `d` | `n > 0` | definition |
| `properUnitaryDivisors_eq_erase` | proper unitary divisors = unitary divisors minus `n` | `n > 0` | definition |
| `isUnitaryPerfect_iff_sigmaStar` | unitary perfect iff `n > 0` and `σ*(n) = 2n` | none | previous row |
| `prime_pow_dvd_or_of_coprime` | `p^a ∣ d*e` gives `p^a ∣ d` or `p^a ∣ e` | `p` prime, `d`, `e` coprime | mathlib |
| `unitaryDivisors_prime_pow_mul` | `U(p^a m) = U(m) ∪ p^a U(m)` | `p` prime, `m > 0`, `p^a`, `m` coprime | previous row |
| `sigmaStar_prime_pow_mul` | `σ*(p^a m) = (1+p^a) σ*(m)` | as above, `a > 0` | previous row, disjointness |
| `sigmaStar_prime_pow` | `σ*(p^a) = 1+p^a` | `p` prime, `a > 0` | `sigmaStar_prime_pow_mul` |
| `sigmaStar_eq_prod` | `σ*(n) = ∏_{p∣n} (1+p^{v_p(n)})` | `n > 0` | strong induction on `sigmaStar_prime_pow_mul` |
| `isUnitaryPerfect_iff_prod` | unitary perfect iff `∏(1+p^{v_p}) = 2∏p^{v_p}` | `n > 0` | `sigmaStar_eq_prod` |
| `not_isUnitaryPerfect_one`, `not_isUnitaryPerfect_prime_pow` | `1` and `p^a` (any `a ≥ 0`) are not unitary perfect | `p` prime | `sigmaStar_prime_pow` |
| `two_block_mul_eq_six` | `(1+A)(1+B) = 2AB` gives `AB = 6` | `A, B ≥ 2` | arithmetic |
| `prod_eq_six_of_card_le_two` | `∏(1+A_p) = 2∏A_p` gives `∏A_p = 6`. **Abstract block-product lemma: not itself about divisors** | at most 2 blocks, each `≥ 2` | previous row |
| `isUnitaryPerfect_and_card_le_two_iff` | unitary perfect and `ω(n) ≤ 2` iff `n = 6` | none | previous row, `isUnitaryPerfect_iff_prod`, `isUnitaryPerfect_6` |
| `two_pow_card_erase_two_dvd_sigmaStar` | `2^{#odd primes dividing n} ∣ σ*(n)` | `n > 0` | `sigmaStar_eq_prod` |
| `IsUnitaryPerfect.two_pow_dvd` | `2^{ω(n)-1} ∣ 2n` | unitary perfect | previous row |
| `IsUnitaryPerfect.even`, `not_isUnitaryPerfect_of_odd` | unitary perfect numbers are even | unitary perfect / odd | previous row, `ω ≤ 2` classification |
| `IsUnitaryPerfect.card_primeFactors_le` | `ω(n) ≤ v₂(n)+2` | unitary perfect | `two_pow_dvd` |
| `IsUnitaryPerfect.sum_factorization_two_eq` | `∑_{p∣n, p≠2} v₂(1+p^{v_p(n)}) = v₂(n)+1` | unitary perfect | `sigmaStar_eq_prod`, evenness |
| `sum_factorization_le_of_prod_dvd` | if `∏_{i∈s} f i ∣ M`, then `∑_{i∈t} v_q(f i) ≤ v_q(M)`. General lemma, any `q` | `t ⊆ s`, all `f i > 0`, `M > 0` | mathlib `Nat.factorization_prod_apply`, `Nat.factorization_le_iff_dvd` |
| `IsUnitaryPerfect.sum_factorization_eq` | for every `q`, `∑_{p∣n} v_q(1+p^{v_p(n)}) = v_q(n) + [q = 2]` | unitary perfect | `sigmaStar_eq_prod` |
| `IsUnitaryPerfect.sum_factorization_le` | for any set `t` of primes dividing `n`, `∑_{p∈t} v_q(1+p^{v_p(n)}) ≤ v_q(n) + [q = 2]` | unitary perfect, `t ⊆ n.primeFactors` | `sum_factorization_le_of_prod_dvd`, `sigmaStar_eq_prod` |
| `IsUnitaryPerfect.dvd_of_dvd_one_add_block` | an odd prime dividing `1+p^{v_p(n)}` divides `n` | unitary perfect, `p ∣ n`, `q` prime, `q ≠ 2` | `sigmaStar_eq_prod` |

The original request asked for "no unitary perfect number with `ω(n) ≤ 2`". That is false,
since 6 is one; the classification above replaces it.

## Certificates

No divisor set is enumerated and no Python certificate is used.

| Certificate field / verifier line | Certified identity |
|---|---|
| `sigmaStar_6`, `isUnitaryPerfect_6` | `6 = 2·3`, `3·4 = 12 = 2·6` |
| `sigmaStar_60`, `isUnitaryPerfect_60` | `60 = 4·3·5`, `5·4·6 = 120 = 2·60` |
| `sigmaStar_90`, `isUnitaryPerfect_90` | `90 = 2·9·5`, `3·10·6 = 180 = 2·90` |
| `sigmaStar_87360`, `isUnitaryPerfect_87360` | `87360 = 64·3·5·7·13`, `65·4·6·8·14 = 174720 = 2·87360` |

## External Theorems Ledger

Zero external theorems used beyond Lean 4 and mathlib.

## Verification

Run `./audit.sh` from this directory. Its two main commands are
`rm -rf .lake/build && lake build` and `lake env lean -M 3072 Audit.lean`. In the recorded run
(`cold-audit.log`) both exited 0, and all 42 theorems depend only on `propext`,
`Classical.choice` and `Quot.sound`.

"Cold" means all five of this package's modules were rebuilt while the prebuilt mathlib was
reused. The run used a symlink to an existing local mathlib checkout at the pinned revision;
downloading the dependencies on a fresh machine was not tested.
