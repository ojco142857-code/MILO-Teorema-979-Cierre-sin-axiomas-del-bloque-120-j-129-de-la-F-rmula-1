/-!
# Teorema #979 del Índice Maestro de MILO (`f1_12`)

Extracto puro del Teorema `#979`, correspondiente a la declaración pública `f1_12`
en `FORMAL_N3/CierreAislado6M_8_55.lean` (Sección `8.55`, línea 216).

Certifica incondicionalmente el cierre del bloque `120 ≤ j ≤ 129` de la Fórmula 1
(`g(j) = (83521 + (2*j + 1)^2) / 2`) en el punto aislado `k1 = t = m0 = 1` hasta
`N_* ≤ 6034536`, sin `Nat.sqrt` y sin `native_decide`, empleando la criba de 15
módulos de residuos cuadráticos (`16, 9, 5, 7, 11, 13, 19, 23, 29, 31, 37, 41, 43, 47, 53`),
el filtro `pasaFiltrosN854` y la coprimalidad `Nat.gcd g n = 1`.

- Cero `sorry`, cero `sorryAx`, sin `native_decide`; solo axiomas estándar.
-/

namespace CuadradosMagicos3x3.Nivel3.Seccion8_55.CierreAislado6M

def esNoResiduo17 (n : Nat) : Bool :=
  let r := n % 17
  r == 3 || r == 5 || r == 6 || r == 7 || r == 10 || r == 11 || r == 12 || r == 14

def pasaFiltrosN854 (n : Nat) : Bool :=
  (n % 8 == 1) && esNoResiduo17 n && (!(n % 3 == 0) || (n % 9 == 0))

def esSq16 (x : Nat) : Bool :=
  let r := x % 16; r == 0 || r == 1 || r == 4 || r == 9
def esSq9 (x : Nat) : Bool :=
  let r := x % 9; r == 0 || r == 1 || r == 4 || r == 7
def esSq5 (x : Nat) : Bool :=
  let r := x % 5; r == 0 || r == 1 || r == 4
def esSq7 (x : Nat) : Bool :=
  let r := x % 7; r == 0 || r == 1 || r == 2 || r == 4
def esSq11 (x : Nat) : Bool :=
  let r := x % 11; r == 0 || r == 1 || r == 3 || r == 4 || r == 5 || r == 9
def esSq13 (x : Nat) : Bool :=
  let r := x % 13; r == 0 || r == 1 || r == 3 || r == 4 || r == 9 || r == 10 || r == 12
def esSq19 (x : Nat) : Bool :=
  let r := x % 19
  r == 0 || r == 1 || r == 4 || r == 5 || r == 6 || r == 7 || r == 9 || r == 11 || r == 16 || r == 17
def esSq23 (x : Nat) : Bool :=
  let r := x % 23
  r == 0 || r == 1 || r == 2 || r == 3 || r == 4 || r == 6 || r == 8 || r == 9 || r == 12 ||
  r == 13 || r == 16 || r == 18
def esSq29 (x : Nat) : Bool :=
  let r := x % 29
  r == 0 || r == 1 || r == 4 || r == 5 || r == 6 || r == 7 || r == 9 || r == 13 || r == 16 ||
  r == 20 || r == 22 || r == 23 || r == 24 || r == 25 || r == 28
def esSq31 (x : Nat) : Bool :=
  let r := x % 31
  r == 0 || r == 1 || r == 2 || r == 4 || r == 5 || r == 7 || r == 8 || r == 9 || r == 10 ||
  r == 14 || r == 16 || r == 18 || r == 19 || r == 20 || r == 25 || r == 28
def esSq37 (x : Nat) : Bool :=
  let r := x % 37
  r == 0 || r == 1 || r == 3 || r == 4 || r == 7 || r == 9 || r == 10 || r == 11 || r == 12 ||
  r == 16 || r == 21 || r == 25 || r == 26 || r == 27 || r == 28 || r == 30 || r == 33 ||
  r == 34 || r == 36
def esSq41 (x : Nat) : Bool :=
  let r := x % 41
  r == 0 || r == 1 || r == 2 || r == 4 || r == 5 || r == 8 || r == 9 || r == 10 || r == 16 ||
  r == 18 || r == 20 || r == 21 || r == 23 || r == 25 || r == 31 || r == 32 || r == 33 ||
  r == 36 || r == 37 || r == 39 || r == 40
def esSq43 (x : Nat) : Bool :=
  let r := x % 43
  r == 0 || r == 1 || r == 4 || r == 6 || r == 9 || r == 10 || r == 11 || r == 13 || r == 14 ||
  r == 15 || r == 16 || r == 17 || r == 21 || r == 23 || r == 24 || r == 25 || r == 31 ||
  r == 35 || r == 36 || r == 38 || r == 40 || r == 41
def esSq47 (x : Nat) : Bool :=
  let r := x % 47
  r == 0 || r == 1 || r == 2 || r == 3 || r == 4 || r == 6 || r == 7 || r == 8 || r == 9 ||
  r == 12 || r == 14 || r == 16 || r == 17 || r == 18 || r == 21 || r == 24 || r == 25 ||
  r == 27 || r == 28 || r == 32 || r == 34 || r == 36 || r == 37 || r == 42
def esSq53 (x : Nat) : Bool :=
  let r := x % 53
  r == 0 || r == 1 || r == 4 || r == 6 || r == 7 || r == 9 || r == 10 || r == 11 || r == 13 ||
  r == 15 || r == 16 || r == 17 || r == 24 || r == 25 || r == 28 || r == 29 || r == 36 ||
  r == 37 || r == 38 || r == 40 || r == 42 || r == 43 || r == 44 || r == 46 || r == 47 ||
  r == 49 || r == 52

def pasaQR6M (x : Nat) : Bool :=
  esSq16 x && esSq9 x && esSq5 x && esSq7 x && esSq11 x && esSq13 x && esSq19 x &&
  esSq23 x && esSq29 x && esSq31 x && esSq37 x && esSq41 x && esSq43 x && esSq47 x && esSq53 x

def allRange : Nat → Nat → (Nat → Bool) → Bool
  | _, 0, _ => true
  | a, n + 1, f => f a && allRange (a + 1) n f

def parLibre6M (g g2 r0 q : Nat) : Bool :=
  let k := r0 + 289 * q
  let k9 := 9 * k * k
  if g2 < k9 then true
  else
    let l2 := g2 - k9
    if !pasaQR6M l2 then true
    else
      let n := (g2 - 8 * k * k) / 289
      if n == 0 || 6034536 < n then true
      else if !pasaFiltrosN854 n then true
      else Nat.gcd g n != 1

def raizLibre6M (g g2 c : Nat) : Bool :=
  let r0 := (c * g) % 289
  allRange 0 50 (parLibre6M g g2 r0) &&
  allRange 50 50 (parLibre6M g g2 r0) &&
  allRange 100 50 (parLibre6M g g2 r0)

def gLibre6M (g : Nat) : Bool :=
  if g % 17 == 0 || g % 2 == 0 || 125282 < g then true
  else
    let g2 := g * g
    raizLibre6M g g2 61 && raizLibre6M g g2 228

def f1Libre (inicio len : Nat) : Bool :=
  allRange inicio len (fun j => gLibre6M ((83521 + (2 * j + 1) * (2 * j + 1)) / 2))

/-- **Teorema `#979` del Índice Maestro de MILO** (`f1_12`).
Cierre incondicional del bloque `120 ≤ j ≤ 129` de la Fórmula 1 (`g(j) ∈ [70801, 75301]`)
en el sector aislado `N_* ≤ 6034536`. -/
theorem f1_12 : f1Libre 120 10 = true := by decide

#print axioms f1_12

end CuadradosMagicos3x3.Nivel3.Seccion8_55.CierreAislado6M
