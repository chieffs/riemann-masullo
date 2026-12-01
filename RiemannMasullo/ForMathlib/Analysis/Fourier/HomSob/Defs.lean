module

public import RiemannMasullo.ForMathlib.Analysis.Fourier.BesselInterpolation

/-!
# Homogeneous Sobolev forms of piecewise polynomials: definitions

A piecewise polynomial with rational data is a list of `Piece`s, each a polynomial with rational
coefficients on a half-open interval `[a, b)` with rational ends. This file defines its real and
complex functions (`pwFun`, `pwFunC`), the homogeneous Sobolev form
`homSobForm u s = (2π)⁻¹ ∫ |τ|^{2s} |û τ|²`, and the computable data of the closed form of
`homSobForm` (Lemma C.1 of the B1 certificate): the brackets `bracketAt`, the distances `diffs`,
the closed form `closedForm`, and the hypothesis check `admissible`. The computable definitions
avoid well-founded recursion, `Finset` and `Polynomial`, so that they can be evaluated by
`decide +kernel` on rational data. The closed form itself is proved in
`RiemannMasullo.ForMathlib.Analysis.Fourier.HomSob.ClosedForm`.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 3

namespace RiemannMasullo
namespace HomSob

/-- A polynomial piece with rational data: `t ↦ ∑ᵢ c[i] tⁱ` on `[a, b)`, zero elsewhere. -/
structure Piece where
  a : ℚ
  b : ℚ
  c : List ℚ
  deriving DecidableEq

/-- Horner evaluation over `ℚ` (index `i` of `c` is the coefficient of `tⁱ`). -/
def qEval : List ℚ → ℚ → ℚ
  | [], _ => 0
  | c :: cs, x => c + x * qEval cs x

/-- Horner evaluation over `ℝ`. -/
noncomputable def rEval : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * rEval cs x

/-- The real function of a piece. -/
noncomputable def Piece.toFun (P : Piece) (t : ℝ) : ℝ :=
  if (P.a : ℝ) ≤ t ∧ t < (P.b : ℝ) then rEval P.c t else 0

/-- The real function of a list of pieces: the sum of its pieces. -/
noncomputable def pwFun (ps : List Piece) (t : ℝ) : ℝ := (ps.map fun P ↦ P.toFun t).sum

/-- The homogeneous Sobolev form `Q(u, s) = (2π)⁻¹ ∫ |τ|^{2s} |û τ|²`, `û τ = ∫ u t e^{-iτt} dt`,
written with `angularInvFourier u = û / (2π)`. -/
noncomputable def homSobForm (u : ℝ → ℂ) (s : ℝ) : ℝ :=
  2 * Real.pi * ∫ τ : ℝ, |τ| ^ (2 * s) * ‖angularInvFourier u τ‖ ^ 2

/-- `c(b) = 1 / (2 Γ(b) cos(π b / 2))`. -/
noncomputable def cb (b : ℝ) : ℝ := 1 / (2 * Real.Gamma b * Real.cos (Real.pi * b / 2))

/-- Coefficients of the derivative (auxiliary: index shift `n`). -/
def qDerivAux : ℕ → List ℚ → List ℚ
  | _, [] => []
  | n, c :: cs => ((n : ℚ) * c) :: qDerivAux (n + 1) cs

/-- Coefficients of the derivative. -/
def qDeriv (c : List ℚ) : List ℚ := (qDerivAux 0 c).tail

/-- Coefficients of the `j`-th derivative. -/
def qDerivN : ℕ → List ℚ → List ℚ
  | 0, c => c
  | j + 1, c => qDerivN j (qDeriv c)

/-- The endpoints of the pieces with their signs: `(a, +1, c)` and `(b, -1, c)`. -/
def endpoints (ps : List Piece) : List (ℚ × ℚ × List ℚ) :=
  ps.flatMap fun P ↦ [(P.a, 1, P.c), (P.b, -1, P.c)]

/-- Falling factorial `q (q - 1) ⋯ (q - n + 1)`. -/
def fallingQ (q : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => fallingQ q n * (q - n)

/-- The contribution to the bracket at the distance `d > 0`: the sum over pairs of endpoints at
distance `d` and orders `j, j' ≤ K` of
`(±P^{(j)}(x)) (±P'^{(j')}(x')) (-1)^{K-j} [q]_n sgn(x - x')^n |x - x'|^{-n}`, `n = 2K - j - j'`,
`q = 2K + 1 - 2s`. -/
def bracketAt (ps : List Piece) (K : ℕ) (s d : ℚ) : ℚ :=
  let q := 2 * K + 1 - 2 * s
  let es := endpoints ps
  (es.map fun e ↦ (es.map fun e' ↦
    if |e.1 - e'.1| = d then
      ((List.range (K + 1)).map fun j ↦ ((List.range (K + 1)).map fun j' ↦
        let n := 2 * K - j - j'
        let sg : ℚ := (if e.1 - e'.1 > 0 ∨ n % 2 = 0 then 1 else -1) * (if (K - j) % 2 = 0 then 1 else -1)
        e.2.1 * qEval (qDerivN j e.2.2) e.1 * (e'.2.1 * qEval (qDerivN j' e'.2.2) e'.1) *
          sg * fallingQ q n / d ^ n).sum).sum
    else 0).sum).sum

/-- The distinct positive distances between endpoints. -/
def diffs (ps : List Piece) : List ℚ :=
  let es := endpoints ps
  ((es.flatMap fun e ↦ es.map fun e' ↦ |e.1 - e'.1|).filter (· > 0)).dedup

/-- The closed form `c(b) Σ_d R_d d^q`, `b = 2K + 2 - 2s`, `q = b - 1`. -/
noncomputable def closedForm (ps : List Piece) (K : ℕ) (s : ℚ) : ℝ :=
  cb (2 * K + 2 - 2 * s) *
    ((diffs ps).map fun d ↦ (bracketAt ps K s d : ℝ) * (d : ℝ) ^ ((2 * K + 1 - 2 * s : ℚ) : ℝ)).sum

/-- Total jump of the `j`-th derivative at `x`. -/
def jumpAt (ps : List Piece) (x : ℚ) (j : ℕ) : ℚ :=
  ((endpoints ps).map fun e ↦ if e.1 = x then e.2.1 * qEval (qDerivN j e.2.2) x else 0).sum

/-- `∫ tᵏ u(t) dt`. -/
def momentQ (ps : List Piece) (k : ℕ) : ℚ :=
  (ps.map fun P ↦ ((List.range P.c.length).map fun i ↦
    P.c.getD i 0 * (P.b ^ (i + k + 1) - P.a ^ (i + k + 1)) / ((i + k + 1 : ℕ) : ℚ)).sum).sum

/-- The number of moments that must vanish at order `s`: least `r ≥ 0` with `2r + 2s > -1`. -/
def momentsNeeded (s : ℚ) : ℕ := if 2 * s > -1 then 0 else Int.toNat (⌊(-1 - 2 * s) / 2⌋ + 1)

/-- The hypotheses of Lemma C.1, as a computable check: pieces nondegenerate, degree `≤ K`,
(H) at every endpoint, (L), and `2s` not an odd integer. -/
def admissible (ps : List Piece) (K : ℕ) (s : ℚ) : Bool :=
  ps.all (fun P ↦ decide (P.a < P.b) && decide (P.c.length ≤ K + 1)) &&
  ((endpoints ps).all fun e ↦ (List.range (K + 1)).all fun j ↦ (List.range (K + 1)).all fun j' ↦
    decide (jumpAt ps e.1 j = 0 ∨ jumpAt ps e.1 j' = 0 ∨ 2 * s < (j + j' + 1 : ℕ))) &&
  ((List.range (momentsNeeded s)).all fun k ↦ decide (momentQ ps k = 0)) &&
  !(decide ((2 * s).den = 1) && decide ((2 * s).num % 2 = 1))

/-- The function of a list of pieces, as a complex function. -/
noncomputable def pwFunC (ps : List Piece) (t : ℝ) : ℂ := (pwFun ps t : ℂ)

/-! ## Tests (kernel evaluation) -/

/-- The test function `Ψ_μ = |t - 1| - 1/2 + μ` on `[0, 2)`, as two pieces. -/
def psiPieces (μ : ℚ) : List Piece := [⟨0, 1, [1/2 + μ, -1]⟩, ⟨1, 2, [-3/2 + μ, 1]⟩]

example : diffs (psiPieces 0) = [2, 1] := by decide +kernel
example : bracketAt (psiPieces 0) 1 (1/8) 1 = 3 := by decide +kernel
example : bracketAt (psiPieces 0) 1 (1/8) 2 = -19/128 := by decide +kernel
example : admissible (psiPieces 0) 1 (1/8) = true := by decide +kernel
example : admissible (psiPieces 0) 1 (9/16) = false := by decide +kernel
example : admissible (psiPieces (-1/2)) 1 (9/16) = true := by decide +kernel
example : bracketAt (psiPieces (-1/2)) 1 (9/16) 1 = -8 := by decide +kernel
example : bracketAt (psiPieces (-1/2)) 1 (9/16) 2 = 2 := by decide +kernel
example : bracketAt [⟨0, 1, [1]⟩] 0 (-1/4) 1 = -2 := by decide +kernel
example : admissible [⟨0, 1, [1]⟩] 0 (-1/4) = true := by decide +kernel
example : admissible (psiPieces 0) 1 (-17/32) = true := by decide +kernel
example : admissible (psiPieces (1/4)) 1 (-17/32) = false := by decide +kernel

end HomSob
end RiemannMasullo
