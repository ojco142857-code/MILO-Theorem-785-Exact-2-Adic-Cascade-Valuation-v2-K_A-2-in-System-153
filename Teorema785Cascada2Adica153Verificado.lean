import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Teorema #785 de MILO (`ocho_dvd_a_y_cuatro_dvd_KA_en_153`) — Verificación Estructural Completa

Este módulo certifica el Teorema #785 junto con cinco motores estructurales:
1. Reforzamiento estructural sin `hb` (`reforzamiento_sin_hb_en_153`): demuestra que `F % 2 = 1`
   y `KA^2 = 16 * F^2 + 306 * a^2` por sí solas ya fuerzan `(8 : ℤ) ∣ a ∧ (4 : ℤ) ∣ KA`.
2. Sistema reducido tras la cascada (`a = 8 a₃, KA = 4 k₂`) y valuación 2-ádica exacta
   `v₂(KA) = 2` (`4 ∣ KA ∧ ¬ (8 ∣ KA)`), demostrando la optimalidad incondicional de `4 ∣ KA`.
3. Cota mínima estricta `47 ≤ |F|` cuando `a ≠ 0` (`cota_minima_F_47_si_a_ne_zero`).
4. Testigos aritméticos exactos de necesidad de `hKA` y optimalidad de `a₃ = 1` y `v₂(KA) = 2`.
5. Teorema Maestro unificado (`teorema_785_maestro`).
-/

namespace MILO.Teorema785Verificado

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

/-! ### Motor 1 — Reforzamiento estructural sin `hb`: `hF_odd` y `hKA` solas implican `8 ∣ a ∧ 4 ∣ KA` -/

theorem reforzamiento_sin_hb_en_153 (F a KA : ℤ)
    (hF_odd : F % 2 = 1)
    (hKA : KA ^ 2 = 16 * F ^ 2 + 306 * a ^ 2) :
    (8 : ℤ) ∣ a ∧ (4 : ℤ) ∣ KA := by
  have hF8 : F ^ 2 % 8 = 1 := int_sq_mod8_of_odd F hF_odd
  have h2a : (2 : ℤ) ∣ a := by
    by_contra hna
    have ha_odd : a % 2 = 1 := by
      have : a % 2 ≠ 0 := fun h0 => hna (Int.dvd_of_emod_eq_zero h0)
      omega
    have ha8 : a ^ 2 % 8 = 1 := int_sq_mod8_of_odd a ha_odd
    have hKA8 : KA ^ 2 % 8 = 2 := by
      have : KA ^ 2 % 8 = (16 * (F ^ 2 % 8) + 306 * (a ^ 2 % 8)) % 8 := by
        rw [hKA]; omega
      omega
    rcases int_sq_mod8_aux KA with h0 | h1 | h4 <;> omega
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
    have hk1_8 : k1 ^ 2 % 8 = 6 := by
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

/-- **Teorema #785 de MILO (`ocho_dvd_a_y_cuatro_dvd_KA_en_153`).** -/
theorem ocho_dvd_a_y_cuatro_dvd_KA_en_153 (b F a KA : ℤ)
    (hF_odd : F % 2 = 1)
    (_hb : b ^ 2 = F ^ 2 - 34 * a ^ 2)
    (hKA : KA ^ 2 = 16 * F ^ 2 + 306 * a ^ 2) :
    (8 : ℤ) ∣ a ∧ (4 : ℤ) ∣ KA :=
  reforzamiento_sin_hb_en_153 F a KA hF_odd hKA

/-! ### Motor 2 — Sistema reducido y valuación 2-ádica exacta `v₂(KA) = 2` (`¬ (8 ∣ KA)`) -/

theorem sistema_reducido_y_valuacion_exacta_KA (b F a KA : ℤ)
    (hF_odd : F % 2 = 1)
    (hb : b ^ 2 = F ^ 2 - 34 * a ^ 2)
    (hKA : KA ^ 2 = 16 * F ^ 2 + 306 * a ^ 2) :
    (∃ a3 k2 : ℤ,
      a = 8 * a3 ∧ KA = 4 * k2 ∧
      b ^ 2 = F ^ 2 - 2176 * a3 ^ 2 ∧
      k2 ^ 2 = F ^ 2 + 1224 * a3 ^ 2 ∧
      k2 ^ 2 - b ^ 2 = 3400 * a3 ^ 2 ∧
      k2 % 2 = 1) ∧
    ¬ ((8 : ℤ) ∣ KA) := by
  obtain ⟨⟨a3, ha3⟩, ⟨k2, hk2⟩⟩ := ocho_dvd_a_y_cuatro_dvd_KA_en_153 b F a KA hF_odd hb hKA
  have hb' : b ^ 2 = F ^ 2 - 2176 * a3 ^ 2 := by rw [ha3] at hb; linarith
  have hk2' : k2 ^ 2 = F ^ 2 + 1224 * a3 ^ 2 := by rw [ha3, hk2] at hKA; linarith
  have hdiff : k2 ^ 2 - b ^ 2 = 3400 * a3 ^ 2 := by linarith
  have hF8 : F ^ 2 % 8 = 1 := int_sq_mod8_of_odd F hF_odd
  have hk2_odd : k2 % 2 = 1 := by
    by_contra hne
    have hk2_even : (2 : ℤ) ∣ k2 := Int.dvd_of_emod_eq_zero (by omega)
    rcases hk2_even with ⟨m, rfl⟩
    have h4 : (2 * m) ^ 2 % 4 = 0 := by
      have : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
      rw [this]; omega
    have h1 : (F ^ 2 + 1224 * a3 ^ 2) % 4 = 1 := by omega
    rw [hk2'] at h4
    omega
  refine ⟨⟨a3, k2, ha3, hk2, hb', hk2', hdiff, hk2_odd⟩, ?_⟩
  intro h8
  rcases h8 with ⟨m, hm⟩
  have : k2 = 2 * m := by linarith
  omega

/-! ### Motor 3 — Cota mínima estricta `47 ≤ |F|` cuando `a ≠ 0` -/

theorem cota_minima_F_47_si_a_ne_zero (b F a KA : ℤ)
    (hF_odd : F % 2 = 1)
    (ha_ne : a ≠ 0)
    (hb : b ^ 2 = F ^ 2 - 34 * a ^ 2)
    (hKA : KA ^ 2 = 16 * F ^ 2 + 306 * a ^ 2) :
    2176 ≤ F ^ 2 ∧ 47 ≤ |F| := by
  obtain ⟨⟨a3, ha3⟩, _⟩ := ocho_dvd_a_y_cuatro_dvd_KA_en_153 b F a KA hF_odd hb hKA
  have ha3_ne : a3 ≠ 0 := by intro h0; apply ha_ne; rw [ha3, h0]; ring
  have ha3_sq : 1 ≤ a3 ^ 2 := by
    have : a3 ≤ -1 ∨ 1 ≤ a3 := by omega
    rcases this with h | h <;> nlinarith
  have hF2 : 2176 ≤ F ^ 2 := by
    have hb0 : 0 ≤ b ^ 2 := sq_nonneg b
    rw [ha3] at hb
    nlinarith
  refine ⟨hF2, ?_⟩
  by_contra hlt
  have hle : |F| ≤ 46 := by omega
  rcases abs_cases F with ⟨h1, _⟩ | ⟨h1, _⟩ <;> nlinarith

/-! ### Motor 4 — Testigos exactos de necesidad de `hKA` y optimalidad de `v₂(KA) = 2`, `a₃ = 1` -/

theorem testigos_optimalidad_y_necesidad_153 :
    -- Sin hKA: b=15, F=19 impar, a=2 (8 ∤ 2)
    ((15 : ℤ) ^ 2 = 19 ^ 2 - 34 * 2 ^ 2 ∧ (19 : ℤ) % 2 = 1 ∧ ¬ ((8 : ℤ) ∣ 2)) ∧
    -- Optimalidad de 4 ∣ KA (y 8 ∤ KA, 16 ∤ a): F=25, a=8, KA=172
    ((172 : ℤ) ^ 2 = 16 * 25 ^ 2 + 306 * 8 ^ 2 ∧ (4 : ℤ) ∣ 172 ∧ ¬ ((8 : ℤ) ∣ 172) ∧ ¬ ((16 : ℤ) ∣ 8)) ∧
    -- Optimalidad de a₃=1 en hb: b=15, F=49 impar, a=8 (16 ∤ 8)
    ((15 : ℤ) ^ 2 = 49 ^ 2 - 34 * 8 ^ 2 ∧ (49 : ℤ) % 2 = 1 ∧ ¬ ((16 : ℤ) ∣ 8)) := by
  refine ⟨⟨by norm_num, by norm_num, by omega⟩,
          ⟨by norm_num, ⟨43, by norm_num⟩, by omega, by omega⟩,
          ⟨by norm_num, by norm_num, by omega⟩⟩

/-! ### Motor 5 — Teorema Maestro de integración del Teorema #785 -/

theorem teorema_785_maestro :
    (∀ b F a KA : ℤ, F % 2 = 1 → b ^ 2 = F ^ 2 - 34 * a ^ 2 →
      KA ^ 2 = 16 * F ^ 2 + 306 * a ^ 2 → (8 : ℤ) ∣ a ∧ (4 : ℤ) ∣ KA ∧ ¬ ((8 : ℤ) ∣ KA)) ∧
    (∀ F a KA : ℤ, F % 2 = 1 → KA ^ 2 = 16 * F ^ 2 + 306 * a ^ 2 →
      (8 : ℤ) ∣ a ∧ (4 : ℤ) ∣ KA) ∧
    (∀ b F a KA : ℤ, F % 2 = 1 → a ≠ 0 → b ^ 2 = F ^ 2 - 34 * a ^ 2 →
      KA ^ 2 = 16 * F ^ 2 + 306 * a ^ 2 → 47 ≤ |F|) := by
  refine ⟨?_, reforzamiento_sin_hb_en_153, ?_⟩
  · intro b F a KA hF hb hKA
    have h1 := ocho_dvd_a_y_cuatro_dvd_KA_en_153 b F a KA hF hb hKA
    have h2 := (sistema_reducido_y_valuacion_exacta_KA b F a KA hF hb hKA).2
    exact ⟨h1.1, h1.2, h2⟩
  · intro b F a KA hF ha hb hKA
    exact (cota_minima_F_47_si_a_ne_zero b F a KA hF ha hb hKA).2

#print axioms reforzamiento_sin_hb_en_153
#print axioms ocho_dvd_a_y_cuatro_dvd_KA_en_153
#print axioms sistema_reducido_y_valuacion_exacta_KA
#print axioms cota_minima_F_47_si_a_ne_zero
#print axioms testigos_optimalidad_y_necesidad_153
#print axioms teorema_785_maestro

end MILO.Teorema785Verificado
