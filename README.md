# Logro #33 — Teorema #979 de MILO (`f1_12`)

**Cierre sin axiomas del bloque `120 ≤ j ≤ 129` de la Fórmula 1 (`g(j) ∈ [70801, 75301]`) en el punto aislado `N_* ≤ 6 034 536` mediante criba de 15 residuos cuadráticos**

*Axiom-free closure of the Formula 1 block `120 ≤ j ≤ 129` (`g(j) ∈ [70801, 75301]`) in the isolated point `N_* ≤ 6 034 536` via a 15-modulus quadratic residue sieve*

- **Autor / Author:** Guillermo Antonio Rojas Avilés (MILO, Honda, Tolima, Colombia — https://cuadradosmagicos3x3.com/)
- **Teorema del Índice Maestro:** `#979` (`CuadradosMagicos3x3.Nivel3.Seccion8_55.CierreAislado6M.f1_12`, Sección `8.55`, `FORMAL_N3/CierreAislado6M_8_55.lean`, L216)
- **Verificación formal:** Lean `4.36.0` + Mathlib (`0` errores, `0` warnings, `0 sorry`, `0 sorryAx`, sin `native_decide`; **`0` axiomas** en el extracto puro y solo axiomas estándar en el objetivo verificado)

---

## Español

### Resumen matemático
En el programa **MILO** para el problema del cuadrado mágico $3 \times 3$ de cuadrados estrictamente positivos ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, 8 sumas mágicas, primitividad), la Sección `8.55` cierra el punto aislado $k_1 = t = m_0 = 1$ hasta $N_* \le 6\,034\,536$ (permitiendo el salto $9\times$ del umbral del sector $17 \mid m_G$ hasta $6\,034\,553$).

El **Teorema `#979`** (`f1_12`) certifica —con **`0` axiomas** y sin `Nat.sqrt` ni `native_decide`— el cierre completo del bloque $120 \le j \le 129$ de la Fórmula 1:
$$g(j) = \frac{83521 + (2j + 1)^2}{2} = 41761 + 2j(j + 1) \in [70801,\; 75301],$$
descartando toda solución coprima $(K_1, L_1, N_*)$ en $1 \le N_* \le 6\,034\,536$ sobre las dos ramas $K_1 \equiv \pm 61 g(j) \pmod{289}$ mediante la criba de 15 módulos de residuos cuadráticos (`pasaQR6M`), `pasaFiltrosN854` y $\gcd(g(j), N_*) = 1$.

El módulo verificado (`Teorema979CierreF112Verificado.lean`) demuestra además cinco motores estructurales:
1. **Forma cerrada, paridad y $17$-divisibilidad (`formula1_paridad_y_div17_979`):** para todo $j \in \mathbb{N}$, $g(j) = 41761 + 2j(j+1) \equiv 1 \pmod 4$ y $17 \mid g(j) \iff 17 \mid (2j + 1)$ (eliminando $j = 127$, $g(127) = 74273 = 17^2 \cdot 257$).
2. **Divisibilidad universal por $289$ e identidades de normas (`divisibilidad_289_y_identidades_979`):** $K \equiv 61g \text{ o } 228g \pmod{289} \implies 289 \mid (g^2 - 8K^2)$, más $2312 N_* = 8(K_1^2 + L_1^2)$ y $g^2 = 289 N_* + 8 K_1^2$.
3. **Solidez de la criba y cobertura exacta (`solidez_qr_y_cobertura_979`):** $\forall L \in \mathbb{N},\; \texttt{pasaQR6M}(L^2) = \texttt{true}$, ventana $70801 \le g(j) \le 75301$, y suficiencia del rango $q < 150$.
4. **Puente diofántico completo (`puente_exclusion_bloque_f1_12_979`):** deduce directamente de `f1_12` la contradicción `False` para cualquier tupla diofántica $(j, K_1, L_1, N_*)$ válida en $120 \le j \le 129$ y $1 \le N_* \le 6\,034\,536$.
5. **Testigos exactos de los 3 sobrevivientes QR y necesidad (`testigos_qr_y_necesidad_979`):** de los $1\,513$ pares evaluados, exactamente $3$ sobreviven a `pasaQR6M` ($j = 121, 122, 123$, incluyendo la terna cuadrada exacta $72265^2 = 9 \cdot 6984^2 + 69161^2$ con $\gcd(72265, 16719793) = 97$), todos con $N_* > 6\,034\,536$; y se certifica la insuficiencia de $\bmod 17$ frente a $\bmod 289$ en $(g, K) = (31, 4)$.

### Delimitación honesta del alcance
Este logro cierra incondicionalmente el bloque $120 \le j \le 129$ de la Fórmula 1 dentro del sector aislado $N_* \le 6\,034\,536$ de la Sección `8.55`. **No** cierra por sí solo los restantes bloques `f1_01..f1_20` y `f2_01..f2_10`, ni el rango $N_* \ge 6\,034\,553$, ni el cierre global de $N_3$, ni $9/9$ con $\omega(E) \ge 4$.

---

## English

### Mathematical Summary
In the **MILO** program on the strictly positive $3 \times 3$ magic square of squares ($+z^2 > 0$, 8 magic sums, primitivity), **Theorem `#979`** (`f1_12`) proves —with **`0` axioms** and without `Nat.sqrt` or `native_decide`— the complete exclusion of the Formula 1 block $120 \le j \le 129$ ($g(j) \in [70801, 75301]$) inside the isolated range $1 \le N_* \le 6\,034\,536$.

The verified Lake target (`Teorema979CierreF112Verificado.lean`) proves closed-form parity $g(j) \equiv 1 \pmod 4$, exact $17$-divisibility ($17 \mid g(j) \iff 17 \mid 2j+1$), universal $289$-divisibility on $K \equiv \pm 61g \pmod{289}$, soundness of the 15-modulus quadratic residue sieve, the full Diophantine bridge from `f1_12` to `False`, and exact certification of the 3 QR survivors ($j \in \{121, 122, 123\}$) and necessity witnesses.

### Honest Scope Delimitation
This package unconditionally closes the block $120 \le j \le 129$ of Formula 1 for $1 \le N_* \le 6\,034\,536$. It does **not** by itself close other blocks of Section `8.55`, $N_* \ge 6\,034\,553$, global $N_3$, or the general $9/9$ problem with $\omega(E) \ge 4$.

---

## Contenido del paquete (12 archivos exactos)

| Archivo | Descripción |
| :--- | :--- |
| `Articulo_Cientifico_Teorema_979.pdf` / `.tex` | Artículo científico autocontenido (A4, 4 págs.) |
| `Demostracion_Completa_Teorema_979.pdf` / `.tex` | Demostración paso a paso completa (A4, 5 págs.) |
| `Teorema979CierreF112.lean` | Extracto puro del Teorema `#979` (`f1_12`, 0 axiomas) |
| `Teorema979CierreF112Verificado.lean` | Motores estructurales, puente diofántico y Teorema Maestro |
| `VERIFICACION_FINAL_LEAN.txt` | Resumen certificado de compilación y axiomas |
| `verificacion_lean_registro.txt` | Salida íntegra de compilación en serie (`EXIT_CODE = 0`) |
| `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` | Configuración reproducible de Lake (`v4.36.0`) |
| `README.md` | Documentación científica bilingüe |

## Verificación reproducible (Lean 4.36.0)

```bash
export LEAN_NUM_THREADS=1
lake build Teorema979CierreF112
lake build Teorema979CierreF112Verificado
```
