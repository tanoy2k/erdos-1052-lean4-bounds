module

public import UnitaryPerfect.Product

/-!
# The unitary perfect numbers 6, 60, 90 and 87360

Each value of `sigmaStar` is computed by peeling prime-power blocks; no divisor set is
enumerated.
-/

@[expose] public section

namespace Erdos1052

theorem sigmaStar_6 : sigmaStar 6 = 12 := by
  rw [show (6 : ℕ) = 2 ^ 1 * 3 by norm_num,
    sigmaStar_prime_pow_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sigmaStar_prime (by norm_num)]
  norm_num

theorem sigmaStar_60 : sigmaStar 60 = 120 := by
  rw [show (60 : ℕ) = 2 ^ 2 * (3 ^ 1 * 5) by norm_num,
    sigmaStar_prime_pow_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sigmaStar_prime_pow_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sigmaStar_prime (by norm_num)]
  norm_num

theorem sigmaStar_90 : sigmaStar 90 = 180 := by
  rw [show (90 : ℕ) = 2 ^ 1 * (3 ^ 2 * 5) by norm_num,
    sigmaStar_prime_pow_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sigmaStar_prime_pow_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sigmaStar_prime (by norm_num)]
  norm_num

theorem sigmaStar_87360 : sigmaStar 87360 = 174720 := by
  rw [show (87360 : ℕ) = 2 ^ 6 * (3 ^ 1 * (5 ^ 1 * (7 ^ 1 * 13))) by norm_num,
    sigmaStar_prime_pow_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sigmaStar_prime_pow_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sigmaStar_prime_pow_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sigmaStar_prime_pow_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sigmaStar_prime (by norm_num)]
  norm_num

theorem isUnitaryPerfect_6 : IsUnitaryPerfect 6 :=
  isUnitaryPerfect_iff_sigmaStar.2 ⟨by norm_num, by rw [sigmaStar_6]⟩

theorem isUnitaryPerfect_60 : IsUnitaryPerfect 60 :=
  isUnitaryPerfect_iff_sigmaStar.2 ⟨by norm_num, by rw [sigmaStar_60]⟩

theorem isUnitaryPerfect_90 : IsUnitaryPerfect 90 :=
  isUnitaryPerfect_iff_sigmaStar.2 ⟨by norm_num, by rw [sigmaStar_90]⟩

theorem isUnitaryPerfect_87360 : IsUnitaryPerfect 87360 :=
  isUnitaryPerfect_iff_sigmaStar.2 ⟨by norm_num, by rw [sigmaStar_87360]⟩

end Erdos1052
