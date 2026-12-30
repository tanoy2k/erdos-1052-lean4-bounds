module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic

/-!
# Unitary divisors and unitary perfect numbers

`properUnitaryDivisors` and `IsUnitaryPerfect` are copied verbatim from the
Formal Conjectures statement of Erdős Problem 1052 (Copyright 2025 The Formal Conjectures
Authors, Apache License 2.0). Everything else in this package is
derived from these divisor-level definitions; no Euler product is built into a definition.
-/

@[expose] public section

namespace Erdos1052

/-- A proper unitary divisor of `n` is a divisor `d < n` coprime to `n / d`. -/
def properUnitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ Finset.Ico 1 n | d ∣ n ∧ d.Coprime (n / d)}

/-- `n > 0` is unitary perfect if it is the sum of its proper unitary divisors. -/
def IsUnitaryPerfect (n : ℕ) : Prop :=
  ∑ i ∈ properUnitaryDivisors n, i = n ∧ 0 < n

/-- All unitary divisors of `n`, including `n` itself. -/
def unitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ n.divisors | d.Coprime (n / d)}

/-- The sum of all unitary divisors of `n`. -/
def sigmaStar (n : ℕ) : ℕ := ∑ d ∈ unitaryDivisors n, d

theorem mem_unitaryDivisors {n d : ℕ} (hn : 0 < n) :
    d ∈ unitaryDivisors n ↔ d ∣ n ∧ d.Coprime (n / d) := by
  simp [unitaryDivisors, hn.ne']

/-- Division-free description: unitary divisors are the left factors of coprime
factorizations of `n`. -/
theorem mem_unitaryDivisors_iff_exists {n d : ℕ} (hn : 0 < n) :
    d ∈ unitaryDivisors n ↔ ∃ e, d * e = n ∧ d.Coprime e := by
  rw [mem_unitaryDivisors hn]
  constructor
  · rintro ⟨h, hc⟩
    exact ⟨n / d, Nat.mul_div_cancel' h, hc⟩
  · rintro ⟨e, rfl, hc⟩
    have hd : 0 < d := Nat.pos_of_mul_pos_right hn
    exact ⟨dvd_mul_right d e, by rwa [Nat.mul_div_cancel_left e hd]⟩

theorem self_mem_unitaryDivisors {n : ℕ} (hn : 0 < n) : n ∈ unitaryDivisors n :=
  (mem_unitaryDivisors_iff_exists hn).2 ⟨1, by simp, by simp⟩

/-- The proper unitary divisors are the unitary divisors with `n` removed. -/
theorem properUnitaryDivisors_eq_erase {n : ℕ} (hn : 0 < n) :
    properUnitaryDivisors n = (unitaryDivisors n).erase n := by
  ext d
  rw [Finset.mem_erase, mem_unitaryDivisors hn]
  simp only [properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨_, h⟩, hd⟩
    exact ⟨h.ne, hd⟩
  · rintro ⟨h, hd⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd.1 hn, lt_of_le_of_ne (Nat.le_of_dvd hn hd.1) h⟩, hd⟩

theorem sigmaStar_eq_sum_proper_add {n : ℕ} (hn : 0 < n) :
    sigmaStar n = ∑ d ∈ properUnitaryDivisors n, d + n := by
  rw [properUnitaryDivisors_eq_erase hn, sigmaStar,
    Finset.sum_erase_add _ _ (self_mem_unitaryDivisors hn)]

/-- The proper-divisor definition agrees with `σ*(n) = 2n` for positive `n`. -/
theorem isUnitaryPerfect_iff_sigmaStar {n : ℕ} :
    IsUnitaryPerfect n ↔ 0 < n ∧ sigmaStar n = 2 * n := by
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨hn, ?_⟩
    rw [sigmaStar_eq_sum_proper_add hn]
    omega
  · rintro ⟨hn, h⟩
    rw [sigmaStar_eq_sum_proper_add hn] at h
    exact ⟨by omega, hn⟩

end Erdos1052
