# Unitary perfect numbers in Lean 4 (partial results on Erdős Problem 1052)

**Erdős Problem 1052 asks whether there are only finitely many unitary perfect numbers.
This package does not answer it. The finiteness conjecture remains open.**

The package proves standard structural facts from the divisor-level definition, with
`IsUnitaryPerfect` copied verbatim from Formal Conjectures:

- `sigmaStar_eq_prod`: for `n > 0`, `σ*(n) = ∏ (1 + p^a)` over the maximal prime powers of `n`
- `isUnitaryPerfect_6`, `_60`, `_90`, `_87360`
- `not_isUnitaryPerfect_prime_pow`, `IsUnitaryPerfect.even`
- `isUnitaryPerfect_and_card_le_two_iff`: unitary perfect with `ω(n) ≤ 2` iff `n = 6`
- `IsUnitaryPerfect.card_primeFactors_le`: `ω(n) ≤ v₂(n) + 2`
- `IsUnitaryPerfect.sum_factorization_two_eq`: over odd blocks, `∑ v₂(1 + p^a) = v₂(n) + 1`
- `IsUnitaryPerfect.sum_factorization_eq` / `_le`: for any `q`, the `q`-adic valuations of the `1 + p^a` sum to `v_q(n) + [q = 2]`, and any subfamily stays within that budget
- `IsUnitaryPerfect.dvd_of_dvd_one_add_block`: an odd prime dividing some `1 + p^a` divides `n`

None of this is new mathematics, and it is weaker than known classifications: Subbarao and
Warren settled `v₂(n) ≤ 6`, and Formal Conjectures links Lean proofs of that result and of evenness.

## Checking it

Requires Lean 4.37.1 and mathlib v4.37.1 (pinned). On a fresh copy run `lake exe cache get`,
then `./audit.sh`. The script deletes only this package's build output, rebuilds, and
checks the axioms of every theorem. `cold-audit.log` is the recorded run.
`AUDIT_BRIDGE.md` maps each theorem to its statement.
