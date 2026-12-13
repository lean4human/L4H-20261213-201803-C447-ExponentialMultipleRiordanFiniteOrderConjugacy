import Mathlib

open PowerSeries

abbrev HeRiordanSymbols (ℓ : ℕ) := PowerSeries ℂ × (Fin ℓ → PowerSeries ℂ)

def heRiordanValid {ℓ : ℕ} (D : HeRiordanSymbols ℓ) : Prop :=
  D.1.constantCoeff = 0 ∧ D.1.coeff 1 ≠ 0 ∧ ∀ r, (D.2 r).constantCoeff ≠ 0

noncomputable def heRiordanSubstitute (F H : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    (Finset.range (n + 1)).sum fun j => H.coeff j * (F ^ j).coeff n

noncomputable def heRiordanMul {ℓ : ℕ} (D E : HeRiordanSymbols ℓ) :
    HeRiordanSymbols ℓ :=
  (heRiordanSubstitute D.1 E.1, fun r => D.2 r * heRiordanSubstitute D.1 (E.2 r))

noncomputable def heRiordanOne (ℓ : ℕ) : HeRiordanSymbols ℓ :=
  (X, fun _ => 1)

noncomputable def heRiordanPow {ℓ : ℕ} (D : HeRiordanSymbols ℓ) :
    ℕ → HeRiordanSymbols ℓ
  | 0 => heRiordanOne ℓ
  | n + 1 => heRiordanMul (heRiordanPow D n) D

def heRiordanFiniteOrder {ℓ : ℕ} (D : HeRiordanSymbols ℓ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ heRiordanPow D n = heRiordanOne ℓ

def heRiordanConjugate {ℓ : ℕ} (D E : HeRiordanSymbols ℓ) : Prop :=
  ∃ C : HeRiordanSymbols ℓ, heRiordanValid C ∧
    heRiordanMul C D = heRiordanMul E C

noncomputable def heRiordanDiagonal {ℓ : ℕ} (a : Fin (ℓ + 1) → ℂˣ) :
    HeRiordanSymbols ℓ :=
  ((a 0 : ℂ) • (X : PowerSeries ℂ), fun r => C (a r.succ : ℂ))

/-- Symbols represent the weighted residue blocks of the exponential matrix. -/
def wishpool_target_prop : Prop :=
  ∀ ℓ : ℕ, 2 ≤ ℓ →
    (∀ D : HeRiordanSymbols ℓ, heRiordanValid D → heRiordanFiniteOrder D →
      ∃! a : Fin (ℓ + 1) → ℂˣ,
        (∀ i, IsOfFinOrder (a i)) ∧ heRiordanConjugate D (heRiordanDiagonal a)) ∧
    (∀ a : Fin (ℓ + 1) → ℂˣ,
      heRiordanFiniteOrder (heRiordanDiagonal a) ↔ ∀ i, IsOfFinOrder (a i))
