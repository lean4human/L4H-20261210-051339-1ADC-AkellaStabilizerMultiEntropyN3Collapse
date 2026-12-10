import Mathlib

open Matrix
open scoped BigOperators

abbrev AkellaCollapse.QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

def AkellaCollapse.qubitX : AkellaCollapse.QubitMatrix := !![0, 1; 1, 0]

def AkellaCollapse.qubitZ : AkellaCollapse.QubitMatrix := !![1, 0; 0, -1]

noncomputable def AkellaCollapse.qubitY : AkellaCollapse.QubitMatrix :=
  Complex.I • (AkellaCollapse.qubitX * AkellaCollapse.qubitZ)

/-- The single-qubit identity and Pauli matrices with phases ±1 and ±i. -/
noncomputable def AkellaCollapse.pauliSet : Set AkellaCollapse.QubitMatrix :=
  {A | ∃ c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ),
    A = c • (1 : AkellaCollapse.QubitMatrix) ∨
      A = c • AkellaCollapse.qubitX ∨
      A = c • AkellaCollapse.qubitY ∨
      A = c • AkellaCollapse.qubitZ}

/-- Tensor product of single-qubit operators in the computational basis. -/
def AkellaCollapse.tensorOp {N : ℕ} (M : Fin N → AkellaCollapse.QubitMatrix) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  Matrix.of fun x y => ∏ i, M i (x i) (y i)

/-- A nonzero state whose span is the common +1 eigenspace of finitely many Pauli words. -/
def AkellaCollapse.StabilizedBy {N : ℕ}
    (S : Set AkellaCollapse.QubitMatrix) (ψ : (Fin N → Fin 2) → ℂ) : Prop :=
  ψ ≠ 0 ∧ ∃ (k : ℕ) (O : Fin k → Fin N → AkellaCollapse.QubitMatrix),
    (∀ a i, O a i ∈ S) ∧
    ∀ w, (∀ a, AkellaCollapse.tensorOp (O a) *ᵥ w = w) ↔ ∃ c : ℂ, w = c • ψ

/-- Translation in the coordinate assigned to `c`; the last party acts as the identity. -/
def AkellaCollapse.shift (n q : ℕ) (c : Fin q) (r : Fin (q - 1) → ZMod n) :
    Fin (q - 1) → ZMod n :=
  fun i => if (i : ℕ) = (c : ℕ) then r i + 1 else r i

/-- The replica contraction on `(ℤ/n)^(q-1)`, with the last party unshifted. -/
noncomputable def AkellaCollapse.Z (n q : ℕ) [NeZero n] {N : ℕ} (col : Fin N → Fin q)
    (ψ : (Fin N → Fin 2) → ℂ) : ℂ :=
  ∑ x : (Fin (q - 1) → ZMod n) → Fin N → Fin 2,
    ∏ r : Fin (q - 1) → ZMod n,
      star (ψ (x r)) * ψ (fun u => x (AkellaCollapse.shift n q (col u) r) u)

/-- The normalized replica multi-entropy, using the real part of the complex quotient. -/
noncomputable def AkellaCollapse.S (n q : ℕ) [NeZero n] {N : ℕ} (col : Fin N → Fin q)
    (ψ : (Fin N → Fin 2) → ℂ) : ℝ :=
  1 / (1 - (n : ℝ)) * (1 / (n : ℝ) ^ (q - 2)) *
    Real.log ((AkellaCollapse.Z n q col ψ / (AkellaCollapse.Z 1 q col ψ) ^ (n ^ (q - 1))).re)

/-- The Rényi tripartite information: four singleton cuts minus three pair cuts. -/
noncomputable def AkellaCollapse.I3 (n : ℕ) [NeZero n] {N : ℕ} (party : Fin N → Fin 4)
    (ψ : (Fin N → Fin 2) → ℂ) : ℝ :=
  AkellaCollapse.S n 2 ((![(0 : Fin 2), 0, 0, 1] : Fin 4 → Fin 2) ∘ party) ψ + -- ABC:D
    AkellaCollapse.S n 2 ((![(0 : Fin 2), 0, 1, 0] : Fin 4 → Fin 2) ∘ party) ψ + -- ABD:C
    AkellaCollapse.S n 2 ((![(0 : Fin 2), 1, 0, 0] : Fin 4 → Fin 2) ∘ party) ψ + -- ACD:B
    AkellaCollapse.S n 2 ((![(1 : Fin 2), 0, 0, 0] : Fin 4 → Fin 2) ∘ party) ψ - -- BCD:A
    (AkellaCollapse.S n 2 ((![(0 : Fin 2), 0, 1, 1] : Fin 4 → Fin 2) ∘ party) ψ + -- AB:CD
      AkellaCollapse.S n 2 ((![(0 : Fin 2), 1, 0, 1] : Fin 4 → Fin 2) ∘ party) ψ + -- AC:BD
      AkellaCollapse.S n 2 ((![(0 : Fin 2), 1, 1, 0] : Fin 4 → Fin 2) ∘ party) ψ) -- AD:BC

/-- The genuine four-party multi-entropy with convention parameter `a`. -/
noncomputable def AkellaCollapse.GM4 (n : ℕ) [NeZero n] (a : ℝ) {N : ℕ} (party : Fin N → Fin 4)
    (ψ : (Fin N → Fin 2) → ℂ) : ℝ :=
  AkellaCollapse.S n 4 party ψ - 1 / 3 *
    (AkellaCollapse.S n 3 ((![(0 : Fin 3), 0, 1, 2] : Fin 4 → Fin 3) ∘ party) ψ + -- AB:C:D
      AkellaCollapse.S n 3 ((![(0 : Fin 3), 1, 0, 2] : Fin 4 → Fin 3) ∘ party) ψ + -- AC:B:D
      AkellaCollapse.S n 3 ((![(0 : Fin 3), 1, 2, 0] : Fin 4 → Fin 3) ∘ party) ψ + -- AD:B:C
      AkellaCollapse.S n 3 ((![(1 : Fin 3), 0, 0, 2] : Fin 4 → Fin 3) ∘ party) ψ + -- BC:A:D
      AkellaCollapse.S n 3 ((![(1 : Fin 3), 0, 2, 0] : Fin 4 → Fin 3) ∘ party) ψ + -- BD:A:C
      AkellaCollapse.S n 3 ((![(1 : Fin 3), 2, 0, 0] : Fin 4 → Fin 3) ∘ party) ψ) + -- CD:A:B
    1 / 3 *
      (AkellaCollapse.S n 2 ((![(0 : Fin 2), 0, 0, 1] : Fin 4 → Fin 2) ∘ party) ψ + -- ABC:D
        AkellaCollapse.S n 2 ((![(0 : Fin 2), 0, 1, 0] : Fin 4 → Fin 2) ∘ party) ψ + -- ABD:C
        AkellaCollapse.S n 2 ((![(0 : Fin 2), 1, 0, 0] : Fin 4 → Fin 2) ∘ party) ψ + -- ACD:B
        AkellaCollapse.S n 2 ((![(1 : Fin 2), 0, 0, 0] : Fin 4 → Fin 2) ∘ party) ψ) - -- BCD:A
    a * AkellaCollapse.I3 n party ψ

/-- Positivity of all n = 3 replica contractions and the four-party collapse. -/
def wishpool_target_prop : Prop :=
  ∀ (N : ℕ) (party : Fin N → Fin 4) (ψ : (Fin N → Fin 2) → ℂ),
    AkellaCollapse.StabilizedBy AkellaCollapse.pauliSet ψ → (∑ x : Fin N → Fin 2, ‖ψ x‖ ^ 2) = 1 →
      (∀ (q : ℕ) (col : Fin N → Fin q),
        0 < (AkellaCollapse.Z 3 q col ψ).re ∧ (AkellaCollapse.Z 3 q col ψ).im = 0) ∧
      ∀ a : ℝ, AkellaCollapse.GM4 3 a party ψ = -(a - 1 / 9) * AkellaCollapse.I3 3 party ψ
