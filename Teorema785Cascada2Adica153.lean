import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Teorema #785 del Índice Maestro de MILO (`ocho_dvd_a_y_cuatro_dvd_KA_en_153`) — Extracto Formal Puro

Fuente original en MILO:
`FORMAL_N3/Sistema153_8_43.lean` (líneas 39–133, Sección 8.43).

Enunciado:
En el sistema acoplado `N_* = 25, m_G = 153` (`b^2 = F^2 - 34 * a^2` y `KA^2 = 16 * F^2 + 306 * a^2`)
con `F` impar (`F % 2 = 1`), una cascada 2-ádica exacta de cinco etapas certifica incondicionalmente:
`(8 : ℤ) ∣ a ∧ (4 : ℤ) ∣ KA`.
-/

namespace MILO.Teorema785

private lemma int_sq_mod8_aux (x : ℤ) :
    x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have hr : x = 8 * (x / 8) + x % 8 := by omega
  have h1 : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by
    have hmul : x ^ 2 = (x % 8) ^ 2 + 8 * (8 * (x / 8) ^ 2 + 2 * (x / 8) * (x % 8)) := by
      conv_lhs => rw [hr]
      ring
    rw [hmul, Int.add_mul_emod_self_left]
  rw [h1]
  have h0 : 0 ≤ x % 8 := Int.emod_nonneg x (by norm_num)
  have h8 : x % 8 < 8 := Int.emod_lt_of_pos x (by norm_num)
  interval_cases (x % 8) <;> decide

private lemma int_sq_mod8_of_odd (x : ℤ) (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have hr : x = 8 * (x / 8) + x % 8 := by omega
  have h1 : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by
    have hmul : x ^ 2 = (x % 8) ^ 2 + 8 * (8 * (x / 8) ^ 2 + 2 * (x / 8) * (x % 8)) := by
      conv_lhs => rw [hr]
      ring
    rw [hmul, Int.add_mul_emod_self_left]
  rw [h1]
  have h0 : 0 ≤ x % 8 := Int.emod_nonneg x (by norm_num)
  have h8 : x % 8 < 8 := Int.emod_lt_of_pos x (by norm_num)
  have hpar : (x % 8) % 2 = 1 := by omega
  interval_cases h : (x % 8) <;> omega

private lemma even_of_sq_even_int (x : ℤ) (h : x ^ 2 % 2 = 0) : (2 : ℤ) ∣ x := by
  have h0 : 0 ≤ x % 2 := Int.emod_nonneg x (by norm_num)
  have h2 : x % 2 < 2 := Int.emod_lt_of_pos x (by norm_num)
  have hsq : x ^ 2 % 2 = (x % 2) ^ 2 % 2 := by
    have hr : x = 2 * (x / 2) + x % 2 := by omega
    have hmul : x ^ 2 = (x % 2) ^ 2 + 2 * (2 * (x / 2) ^ 2 + 2 * (x / 2) * (x % 2)) := by
      conv_lhs => rw [hr]
      ring
    rw [hmul, Int.add_mul_emod_self_left]
  rw [hsq] at h
  have : x % 2 = 0 := by
    interval_cases (x % 2) <;> omega
  exact Int.dvd_of_emod_eq_zero this

/-- **Teorema #785 de MILO (`ocho_dvd_a_y_cuatro_dvd_KA_en_153`):**
    cascada 2-ádica exacta en el sistema `153`. -/
theorem ocho_dvd_a_y_cuatro_dvd_KA_en_153 (b F a KA : ℤ)
    (hF_odd : F % 2 = 1)
    (hb : b ^ 2 = F ^ 2 - 34 * a ^ 2)
    (hKA : KA ^ 2 = 16 * F ^ 2 + 306 * a ^ 2) :
    (8 : ℤ) ∣ a ∧ (4 : ℤ) ∣ KA := by
  have hF8 : F ^ 2 % 8 = 1 := int_sq_mod8_of_odd F hF_odd
  have h2a : (2 : ℤ) ∣ a := by
    by_contra hna
    have ha_odd : a % 2 = 1 := by
      have : a % 2 ≠ 0 := fun h0 => hna (Int.dvd_of_emod_eq_zero h0)
      omega
    have ha8 : a ^ 2 % 8 = 1 := int_sq_mod8_of_odd a ha_odd
    have hb8 : b ^ 2 % 8 = 7 := by
      have : b ^ 2 % 8 = (F ^ 2 % 8 - 34 * (a ^ 2 % 8)) % 8 := by
        rw [hb]; omega
      omega
    rcases int_sq_mod8_aux b with h0 | h1 | h4 <;> omega
  rcases h2a with ⟨a1, rfl⟩
  have h2KA : (2 : ℤ) ∣ KA := by
    apply even_of_sq_even_int
    have : KA ^ 2 = 2 * (8 * F ^ 2 + 612 * a1 ^ 2) := by linarith
    omega
  rcases h2KA with ⟨k1, rfl⟩
  have hk1_eq : k1 ^ 2 = 4 * F ^ 2 + 306 * a1 ^ 2 := by linarith
  have h2a1 : (2 : ℤ) ∣ a1 := by
    by_contra hna1
    have ha1_odd : a1 % 2 = 1 := by
      have : a1 % 2 ≠ 0 := fun h0 => hna1 (Int.dvd_of_emod_eq_zero h0)
      omega
    have ha1_sq : a1 ^ 2 % 8 = 1 := int_sq_mod8_of_odd a1 ha1_odd
    have hk1_8 : k1 ^ 2 % 8 = 2 ∨ k1 ^ 2 % 8 = 6 := by
      have hrem : k1 ^ 2 % 8 = (4 * (F ^ 2 % 8) + 306 * (a1 ^ 2 % 8)) % 8 := by
        rw [hk1_eq]; omega
      omega
    rcases int_sq_mod8_aux k1 with h0 | h1 | h4 <;> omega
  rcases h2a1 with ⟨a2, rfl⟩
  have h2k1 : (2 : ℤ) ∣ k1 := by
    apply even_of_sq_even_int
    have : k1 ^ 2 = 2 * (2 * F ^ 2 + 612 * a2 ^ 2) := by linarith
    omega
  rcases h2k1 with ⟨k2, rfl⟩
  have hk2_eq : k2 ^ 2 = F ^ 2 + 306 * a2 ^ 2 := by linarith
  have h2a2 : (2 : ℤ) ∣ a2 := by
    by_contra hna2
    have ha2_odd : a2 % 2 = 1 := by
      have : a2 % 2 ≠ 0 := fun h0 => hna2 (Int.dvd_of_emod_eq_zero h0)
      omega
    have ha2_sq : a2 ^ 2 % 8 = 1 := int_sq_mod8_of_odd a2 ha2_odd
    have hk2_8 : k2 ^ 2 % 8 = 3 := by
      have hrem : k2 ^ 2 % 8 = (F ^ 2 % 8 + 306 * (a2 ^ 2 % 8)) % 8 := by
        rw [hk2_eq]; omega
      omega
    rcases int_sq_mod8_aux k2 with h0 | h1 | h4 <;> omega
  rcases h2a2 with ⟨a3, rfl⟩
  exact ⟨⟨a3, by ring⟩, ⟨k2, by ring⟩⟩

#print axioms ocho_dvd_a_y_cuatro_dvd_KA_en_153

end MILO.Teorema785
