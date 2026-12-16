import Mathlib.Tactic.Ring
import Teorema979CierreF112

/-!
# Verificación estructural y puente diofántico del Teorema #979 (`f1_12`)

Objetivo Lake autocontenido para el **Logro `#33` — Teorema `#979`** de MILO
(`FORMAL_N3/CierreAislado6M_8_55.lean`, Sección `8.55`, línea 216).

Reexporta `CuadradosMagicos3x3.Nivel3.Seccion8_55.CierreAislado6M.f1_12` y certifica
cinco motores estructurales en Lean 4.36.0 + Mathlib:

1. `formula1_paridad_y_div17_979`: ley universal `∀ j : ℕ`,
   `g(j) = (83521 + (2*j + 1)^2) / 2 = 41761 + 2 * j * (j + 1)`, `g(j) % 4 = 1`,
   y `17 ∣ g(j) ↔ 17 ∣ (2 * j + 1)`.
2. `divisibilidad_289_y_identidades_979`: divisibilidad universal `289 ∣ (g^2 - 8 * K^2)`
   cuando `8 * K^2 ≤ g^2` y `K ≡ 61*g` o `228*g (mod 289)`, junto con las identidades de
   normas `2312 * N_* = 8 * (K1^2 + L1^2)` y `g^2 = 289 * N_* + 8 * K1^2`.
3. `solidez_qr_y_cobertura_979`: solidez formal de la criba de 15 módulos
   (`∀ L : ℕ, pasaQR6M (L * L) = true`), solidez de `allRange`, y suficiencia del rango
   `q < 150` en `120 ≤ j ≤ 129` (`70801 ≤ g(j) ≤ 75301 ≤ 125282` y `9 * K^2 ≤ g^2 → K / 289 < 150`).
4. `puente_exclusion_bloque_f1_12_979`: puente directo desde `f1_12` hasta la inexistencia
   de soluciones coprimas `(K1, L1, N_*)` con `1 ≤ N_* ≤ 6034536`, `120 ≤ j ≤ 129`,
   `17 ∤ g(j)`, `K1 % 289 = (61 * g(j)) % 289 ∨ K1 % 289 = (228 * g(j)) % 289`,
   `L1 * L1 = g(j) * g(j) - 9 * K1 * K1`, `289 * N_* = g(j) * g(j) - 8 * K1 * K1`,
   `pasaFiltrosN854 N_* = true` y `Nat.gcd (g(j)) N_* = 1`.
5. `testigos_qr_y_necesidad_979`: certificación de los 3 sobrevivientes exactos de `pasaQR6M`
   en `j ∈ {121, 122, 123}` (incluyendo la terna cuadrada exacta `72265^2 = 9*6984^2 + 69161^2`
   con `gcd = 97`), exclusión de `j = 127` (`17^2 ∣ 74273`) e insuficiencia de `mod 17` frente
   a `mod 289` en `(g, K) = (31, 4)`.
6. `teorema_maestro_979_f1_12`: síntesis maestra del Logro `#33`.
-/

namespace MILO.Logro33.Teorema979

open CuadradosMagicos3x3.Nivel3.Seccion8_55.CierreAislado6M

def gF1 (j : ℕ) : ℕ := (83521 + (2 * j + 1) * (2 * j + 1)) / 2

/-- Motor 1: Forma cerrada de Fórmula 1, congruencia `g(j) ≡ 1 (mod 4)` y criterio `17 ∣ g(j)`. -/
theorem formula1_paridad_y_div17_979 (j : ℕ) :
    gF1 j = 41761 + 2 * j * (j + 1) ∧
    gF1 j % 4 = 1 ∧
    (17 ∣ gF1 j ↔ 17 ∣ (2 * j + 1)) := by
  have hnum : 83521 + (2 * j + 1) * (2 * j + 1) = 2 * (41761 + 2 * j * (j + 1)) := by ring
  have hclosed : gF1 j = 41761 + 2 * j * (j + 1) := by
    unfold gF1
    rw [hnum, Nat.mul_div_cancel_left _ (by omega)]
  have hpar4 : gF1 j % 4 = 1 := by
    rw [hclosed]
    have heven : 2 ∣ j * (j + 1) := by
      rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with hj | hj
      · exact ⟨(j / 2) * (j + 1), by
          have : j = 2 * (j / 2) := by omega
          calc j * (j + 1) = (2 * (j / 2)) * (j + 1) := by rw [← this]
            _ = 2 * ((j / 2) * (j + 1)) := by ring⟩
      · exact ⟨j * ((j + 1) / 2), by
          have : j + 1 = 2 * ((j + 1) / 2) := by omega
          calc j * (j + 1) = j * (2 * ((j + 1) / 2)) := by rw [← this]
            _ = 2 * (j * ((j + 1) / 2)) := by ring⟩
    obtain ⟨m, hm⟩ := heven
    have h4 : 41761 + 2 * j * (j + 1) = 4 * (10440 + m) + 1 := by
      calc 41761 + 2 * j * (j + 1) = 41761 + 2 * (j * (j + 1)) := by ring
        _ = 41761 + 2 * (2 * m) := by rw [hm]
        _ = 4 * (10440 + m) + 1 := by ring
    rw [h4]
    omega
  refine ⟨hclosed, hpar4, ?_⟩
  have h2g : 2 * gF1 j = 17 * 4913 + (2 * j + 1) * (2 * j + 1) := by
    rw [hclosed]; ring
  constructor
  · intro hdiv
    have hmod0 : ((2 * j + 1) % 17 * ((2 * j + 1) % 17)) % 17 = 0 := by
      have h0 : (2 * gF1 j) % 17 = 0 := by
        obtain ⟨q, hq⟩ := hdiv
        rw [hq]; omega
      rw [h2g] at h0
      have h1 : (17 * 4913 + (2 * j + 1) * (2 * j + 1)) % 17 =
                ((2 * j + 1) % 17 * ((2 * j + 1) % 17)) % 17 := by
        simp [Nat.add_mod, Nat.mul_mod]
      rw [← h1]; exact h0
    have hlt : (2 * j + 1) % 17 < 17 := Nat.mod_lt _ (by omega)
    have hfin : ∀ r : Fin 17, (r.val * r.val) % 17 = 0 → r.val = 0 := by decide
    have hr0 : (2 * j + 1) % 17 = 0 := hfin ⟨(2 * j + 1) % 17, hlt⟩ hmod0
    exact Nat.dvd_of_mod_eq_zero hr0
  · rintro ⟨q, hq⟩
    have h2div : 17 ∣ 2 * gF1 j := by
      rw [h2g, hq]
      refine ⟨4913 + 17 * q * q, ?_⟩; ring
    have hmod0 : (2 * (gF1 j % 17)) % 17 = 0 := by
      have h0 : (2 * gF1 j) % 17 = 0 := Nat.mod_eq_zero_of_dvd h2div
      simpa [Nat.mul_mod] using h0
    have hlt : gF1 j % 17 < 17 := Nat.mod_lt _ (by omega)
    have hfin : ∀ r : Fin 17, (2 * r.val) % 17 = 0 → r.val = 0 := by decide
    exact Nat.dvd_of_mod_eq_zero (hfin ⟨gF1 j % 17, hlt⟩ hmod0)

/-- Motor 2: Divisibilidad universal por `289 = 17^2` en ambas ramas `K ≡ ±61*g (mod 289)`
e identidades algebraicas de normas `6M`. -/
theorem divisibilidad_289_y_identidades_979 :
    (∀ g K : ℕ, 8 * K * K ≤ g * g →
      (K % 289 = (61 * g) % 289 ∨ K % 289 = (228 * g) % 289) →
      289 ∣ (g * g - 8 * K * K)) ∧
    (∀ K1 L1 g N_star : ℤ,
      8 * K1 ^ 2 = g ^ 2 - 289 * N_star →
      8 * L1 ^ 2 = 2601 * N_star - g ^ 2 →
      2312 * N_star = 8 * (K1 ^ 2 + L1 ^ 2) ∧ g ^ 2 = 289 * N_star + 8 * K1 ^ 2) := by
  constructor
  · intro g K hle hbranch
    have hmod_eq : (g * g) % 289 = (8 * K * K) % 289 := by
      rcases hbranch with h1 | h2
      · calc (g * g) % 289
            = (g * g + 289 * (103 * g * g)) % 289 := by
                rw [Nat.add_mul_mod_self_left]
          _ = (8 * (61 * g) * (61 * g)) % 289 := by
                have heq : g * g + 289 * (103 * g * g) = 8 * (61 * g) * (61 * g) := by ring
                rw [heq]
          _ = (8 * ((61 * g) % 289) * ((61 * g) % 289)) % 289 := by
                simp [Nat.mul_mod]
          _ = (8 * (K % 289) * (K % 289)) % 289 := by rw [← h1]
          _ = (8 * K * K) % 289 := by simp [Nat.mul_mod]
      · calc (g * g) % 289
            = (g * g + 289 * (1439 * g * g)) % 289 := by
                rw [Nat.add_mul_mod_self_left]
          _ = (8 * (228 * g) * (228 * g)) % 289 := by
                have heq : g * g + 289 * (1439 * g * g) = 8 * (228 * g) * (228 * g) := by ring
                rw [heq]
          _ = (8 * ((228 * g) % 289) * ((228 * g) % 289)) % 289 := by
                simp [Nat.mul_mod]
          _ = (8 * (K % 289) * (K % 289)) % 289 := by rw [← h2]
          _ = (8 * K * K) % 289 := by simp [Nat.mul_mod]
    have hsub : (g * g - 8 * K * K) % 289 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero hsub
  · intro K1 L1 g N_star hK hL
    constructor <;> omega

private lemma sq_mod_sound (m : ℕ) (hm : 0 < m) (f : ℕ → Bool)
    (hmod : ∀ x, f x = f (x % m))
    (hfin : ∀ r : Fin m, f (r.1 * r.1) = true) (L : ℕ) :
    f (L * L) = true := by
  rw [hmod (L * L), Nat.mul_mod, ← hmod ((L % m) * (L % m))]
  exact hfin ⟨L % m, Nat.mod_lt L hm⟩

private lemma allRange_sound : ∀ n a (f : ℕ → Bool),
    allRange a n f = true → ∀ x, a ≤ x → x < a + n → f x = true
  | 0, _, _, _, _, h1, h2 => by omega
  | n + 1, a, f, h, x, h1, h2 => by
      simp only [allRange, Bool.and_eq_true] at h
      by_cases hax : x = a
      · subst hax; exact h.1
      · exact allRange_sound n (a + 1) f h.2 x (by omega) (by omega)

/-- Motor 3: Solidez de la criba `pasaQR6M` sobre los 15 módulos y cobertura exacta del rango `q < 150`. -/
theorem solidez_qr_y_cobertura_979 :
    (∀ L : ℕ, pasaQR6M (L * L) = true) ∧
    (∀ j : ℕ, 120 ≤ j → j ≤ 129 → 70801 ≤ gF1 j ∧ gF1 j ≤ 75301) ∧
    (∀ g K : ℕ, g ≤ 75301 → 9 * K * K ≤ g * g → K / 289 < 150) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L
    have h16 : esSq16 (L * L) = true := sq_mod_sound 16 (by omega) esSq16 (fun _ => by simp [esSq16]) (by decide) L
    have h9  : esSq9  (L * L) = true := sq_mod_sound 9  (by omega) esSq9  (fun _ => by simp [esSq9])  (by decide) L
    have h5  : esSq5  (L * L) = true := sq_mod_sound 5  (by omega) esSq5  (fun _ => by simp [esSq5])  (by decide) L
    have h7  : esSq7  (L * L) = true := sq_mod_sound 7  (by omega) esSq7  (fun _ => by simp [esSq7])  (by decide) L
    have h11 : esSq11 (L * L) = true := sq_mod_sound 11 (by omega) esSq11 (fun _ => by simp [esSq11]) (by decide) L
    have h13 : esSq13 (L * L) = true := sq_mod_sound 13 (by omega) esSq13 (fun _ => by simp [esSq13]) (by decide) L
    have h19 : esSq19 (L * L) = true := sq_mod_sound 19 (by omega) esSq19 (fun _ => by simp [esSq19]) (by decide) L
    have h23 : esSq23 (L * L) = true := sq_mod_sound 23 (by omega) esSq23 (fun _ => by simp [esSq23]) (by decide) L
    have h29 : esSq29 (L * L) = true := sq_mod_sound 29 (by omega) esSq29 (fun _ => by simp [esSq29]) (by decide) L
    have h31 : esSq31 (L * L) = true := sq_mod_sound 31 (by omega) esSq31 (fun _ => by simp [esSq31]) (by decide) L
    have h37 : esSq37 (L * L) = true := sq_mod_sound 37 (by omega) esSq37 (fun _ => by simp [esSq37]) (by decide) L
    have h41 : esSq41 (L * L) = true := sq_mod_sound 41 (by omega) esSq41 (fun _ => by simp [esSq41]) (by decide) L
    have h43 : esSq43 (L * L) = true := sq_mod_sound 43 (by omega) esSq43 (fun _ => by simp [esSq43]) (by decide) L
    have h47 : esSq47 (L * L) = true := sq_mod_sound 47 (by omega) esSq47 (fun _ => by simp [esSq47]) (by decide) L
    have h53 : esSq53 (L * L) = true := sq_mod_sound 53 (by omega) esSq53 (fun _ => by simp [esSq53]) (by decide) L
    simp [pasaQR6M, h16, h9, h5, h7, h11, h13, h19, h23, h29, h31, h37, h41, h43, h47, h53]
  · intro j hlo hhi
    rw [(formula1_paridad_y_div17_979 j).1]
    have hassoc : 2 * j * (j + 1) = 2 * (j * (j + 1)) := by ring
    have h1 : 120 * 121 ≤ j * (j + 1) := Nat.mul_le_mul hlo (by omega)
    have h2 : j * (j + 1) ≤ 129 * 130 := Nat.mul_le_mul hhi (by omega)
    omega
  · intro g K hg h9k
    by_contra hge
    have hK : 43350 ≤ K := by omega
    have hK2 : 43350 * 43350 ≤ K * K := Nat.mul_le_mul hK hK
    have hg2 : g * g ≤ 75301 * 75301 := Nat.mul_le_mul hg hg
    have hassoc : 9 * K * K = 9 * (K * K) := by ring
    omega

private lemma raizLibre6M_sound (g c K L N : ℕ)
    (hraiz : raizLibre6M g (g * g) c = true)
    (hmod : K % 289 = (c * g) % 289)
    (hq : K / 289 < 150)
    (h9 : 9 * K * K ≤ g * g)
    (hL : L * L = g * g - 9 * K * K)
    (hN : 289 * N = g * g - 8 * K * K)
    (hN1 : 1 ≤ N) (hNhi : N ≤ 6034536)
    (hfilt : pasaFiltrosN854 N = true)
    (hcop : Nat.gcd g N = 1) : False := by
  unfold raizLibre6M at hraiz
  simp only [Bool.and_eq_true] at hraiz
  have hpar : parLibre6M g (g * g) ((c * g) % 289) (K / 289) = true := by
    by_cases h1 : K / 289 < 50
    · exact allRange_sound 50 0 _ hraiz.1.1 (K / 289) (by omega) h1
    · by_cases h2 : K / 289 < 100
      · exact allRange_sound 50 50 _ hraiz.1.2 (K / 289) (by omega) h2
      · exact allRange_sound 50 100 _ hraiz.2 (K / 289) (by omega) hq
  have hKeq : (c * g) % 289 + 289 * (K / 289) = K := by
    rw [← hmod]; omega
  unfold parLibre6M at hpar
  simp only [hKeq] at hpar
  have hnotlt : ¬(g * g < 9 * K * K) := by omega
  have hqr : pasaQR6M (g * g - 9 * K * K) = true := by
    rw [← hL]; exact solidez_qr_y_cobertura_979.1 L
  have hNdiv : (g * g - 8 * K * K) / 289 = N := by
    rw [← hN, Nat.mul_div_cancel_left _ (by omega)]
  simp only [hnotlt, ↓reduceIte, hqr, Bool.not_true, Bool.false_eq_true, hNdiv] at hpar
  have hNcond : ((N == 0) || decide (6034536 < N)) = false := by
    have hne0 : (N == 0) = false := beq_false_of_ne (by omega)
    have hnotgt : decide (6034536 < N) = false := decide_eq_false (by omega)
    simp [hne0, hnotgt]
  rw [hNcond] at hpar
  simp only [Bool.false_eq_true, ↓reduceIte, hfilt, Bool.not_true, hcop] at hpar
  contradiction

/-- Motor 4: Puente diofántico directo desde el Teorema `#979` (`f1_12`) hasta la exclusión
incondicional de toda solución coprima en `120 ≤ j ≤ 129` y `1 ≤ N_* ≤ 6034536`. -/
theorem puente_exclusion_bloque_f1_12_979 (j K L N : ℕ)
    (hjlo : 120 ≤ j) (hjhi : j ≤ 129)
    (h17 : ¬17 ∣ gF1 j)
    (hbranch : K % 289 = (61 * gF1 j) % 289 ∨ K % 289 = (228 * gF1 j) % 289)
    (h9 : 9 * K * K ≤ gF1 j * gF1 j)
    (hL : L * L = gF1 j * gF1 j - 9 * K * K)
    (hN : 289 * N = gF1 j * gF1 j - 8 * K * K)
    (hN1 : 1 ≤ N) (hNhi : N ≤ 6034536)
    (hfilt : pasaFiltrosN854 N = true)
    (hcop : Nat.gcd (gF1 j) N = 1) : False := by
  have hgfree : gLibre6M (gF1 j) = true :=
    allRange_sound 10 120 _ f1_12 j hjlo (by omega)
  have hbounds := solidez_qr_y_cobertura_979.2.1 j hjlo hjhi
  have hpar := (formula1_paridad_y_div17_979 j).2.1
  have hq := solidez_qr_y_cobertura_979.2.2 (gF1 j) K hbounds.2 h9
  unfold gLibre6M at hgfree
  have hguard : ((gF1 j % 17 == 0) || (gF1 j % 2 == 0) || decide (125282 < gF1 j)) = false := by
    have h1 : (gF1 j % 17 == 0) = false := beq_false_of_ne (fun h => h17 (Nat.dvd_of_mod_eq_zero h))
    have h2 : (gF1 j % 2 == 0) = false := beq_false_of_ne (by omega)
    have h3 : decide (125282 < gF1 j) = false := decide_eq_false (by omega)
    simp [h1, h2, h3]
  rw [hguard] at hgfree
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hgfree
  rcases hbranch with h61 | h228
  · exact raizLibre6M_sound (gF1 j) 61 K L N hgfree.1 h61 hq h9 hL hN hN1 hNhi hfilt hcop
  · exact raizLibre6M_sound (gF1 j) 228 K L N hgfree.2 h228 hq h9 hL hN hN1 hNhi hfilt hcop

/-- Motor 5: Certificación de los 3 sobrevivientes exactos de `pasaQR6M` en `j ∈ {121, 122, 123}`,
exclusión de `j = 127` (`17^2 ∣ 74273`) e insuficiencia de `mod 17` frente a `mod 289`. -/
theorem testigos_qr_y_necesidad_979 :
    (gF1 121 = 71285 ∧ pasaQR6M (71285 * 71285 - 9 * 16564 * 16564) = true ∧
     (71285 * 71285 - 8 * 16564 * 16564) / 289 = 9988313 ∧
     pasaFiltrosN854 9988313 = true ∧ Nat.gcd 71285 9988313 = 1 ∧ 6034536 < 9988313) ∧
    (gF1 122 = 71773 ∧ pasaQR6M (71773 * 71773 - 9 * 2220 * 2220) = true ∧
     (71773 * 71773 - 8 * 2220 * 2220) / 289 = 17688361 ∧
     pasaFiltrosN854 17688361 = true ∧ Nat.gcd 71773 17688361 = 1 ∧ 6034536 < 17688361) ∧
    (gF1 123 = 72265 ∧ 72265 * 72265 = 9 * 6984 * 6984 + 69161 * 69161 ∧
     (72265 * 72265 - 8 * 6984 * 6984) / 289 = 16719793 ∧
     pasaFiltrosN854 16719793 = false ∧ Nat.gcd 72265 16719793 = 97 ∧ 6034536 < 16719793) ∧
    (gF1 127 = 74273 ∧ 289 ∣ 74273) ∧
    (4 % 17 = (61 * 31) % 17 ∧ (31 * 31 - 8 * 4 * 4) % 17 = 0 ∧
     (31 * 31 - 8 * 4 * 4) % 289 ≠ 0) := by
  decide

/-- **Teorema Maestro del Logro `#33` (Teorema `#979` de MILO).** -/
theorem teorema_maestro_979_f1_12 :
    (f1Libre 120 10 = true) ∧
    (∀ j : ℕ, gF1 j = 41761 + 2 * j * (j + 1) ∧ gF1 j % 4 = 1 ∧ (17 ∣ gF1 j ↔ 17 ∣ (2 * j + 1))) ∧
    (∀ L : ℕ, pasaQR6M (L * L) = true) ∧
    (∀ j K L N : ℕ, 120 ≤ j → j ≤ 129 → ¬17 ∣ gF1 j →
      (K % 289 = (61 * gF1 j) % 289 ∨ K % 289 = (228 * gF1 j) % 289) →
      9 * K * K ≤ gF1 j * gF1 j → L * L = gF1 j * gF1 j - 9 * K * K →
      289 * N = gF1 j * gF1 j - 8 * K * K → 1 ≤ N → N ≤ 6034536 →
      pasaFiltrosN854 N = true → Nat.gcd (gF1 j) N = 1 → False) := by
  exact ⟨f1_12, formula1_paridad_y_div17_979, solidez_qr_y_cobertura_979.1,
         puente_exclusion_bloque_f1_12_979⟩

#print axioms CuadradosMagicos3x3.Nivel3.Seccion8_55.CierreAislado6M.f1_12
#print axioms formula1_paridad_y_div17_979
#print axioms divisibilidad_289_y_identidades_979
#print axioms solidez_qr_y_cobertura_979
#print axioms puente_exclusion_bloque_f1_12_979
#print axioms testigos_qr_y_necesidad_979
#print axioms teorema_maestro_979_f1_12

end MILO.Logro33.Teorema979
