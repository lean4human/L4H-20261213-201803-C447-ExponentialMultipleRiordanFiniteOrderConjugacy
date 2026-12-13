-- trureturing-ref: 3b461d0bd2ce2178c3804e4a5ae7a24deeaac162
import Target
import D5.S3.Combinatorics.Riordan.Exponential.HeQuestionSixTwo

open PowerSeries RiordanInterleave
open RiordanAverage (Coordinates)

private def heSymbol {ℓ : ℕ} (x : Coordinates ℓ) : HeRiordanSymbols ℓ :=
  (x.substitution, x.multiplier)

private theorem heSymbol_valid {ℓ : ℕ} (x : Coordinates ℓ) :
    heRiordanValid (heSymbol x) :=
  ⟨x.substitution_zero, x.substitution_linear, x.multiplier_unit⟩

private def heCoordinates {ℓ : ℕ} (x : HeRiordanSymbols ℓ) (hx : heRiordanValid x) :
    Coordinates ℓ :=
  ⟨x.1, x.2, hx.1, hx.2.1, hx.2.2⟩

private theorem heSymbol_injective {ℓ : ℕ} :
    Function.Injective (heSymbol : Coordinates ℓ → HeRiordanSymbols ℓ) := by
  intro x y h
  exact Coordinates.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

private theorem heSymbol_one {ℓ : ℕ} :
    heSymbol (1 : Coordinates ℓ) = heRiordanOne ℓ := by
  rfl

private theorem heSymbol_mul {ℓ : ℕ} (x y : Coordinates ℓ) :
    heSymbol (x * y) = heRiordanMul (heSymbol x) (heSymbol y) := by
  apply Prod.ext
  · first
    | rfl
    | ext n
      simp [heSymbol, heRiordanMul, heRiordanSubstitute, mul_comm]
      done
    | exact?
  · funext r
    first
    | rfl
    | congr 1
      ext n
      simp [heSymbol, heRiordanMul, heRiordanSubstitute, mul_comm]
      done
    | exact?

private theorem heSymbol_diagonal {ℓ : ℕ} (a : Fin (ℓ + 1) → ℂˣ) :
    heSymbol (Coordinates.diagonal a) = heRiordanDiagonal a := by
  apply Prod.ext
  · simp only [heSymbol, heRiordanDiagonal, Coordinates.substitution_diagonal]
  · funext r
    simp only [heSymbol, heRiordanDiagonal, Coordinates.multiplier_diagonal]

private theorem heSymbol_pow {ℓ : ℕ} (x : Coordinates ℓ) (n : ℕ) :
    heSymbol (x ^ n) = heRiordanPow (heSymbol x) n := by
  induction n with
  | zero => rw [pow_zero, heRiordanPow, heSymbol_one]
  | succ n ih => rw [pow_succ, heRiordanPow, heSymbol_mul, ih]

private theorem heSymbol_finite {ℓ : ℕ} (x : Coordinates ℓ) :
    heRiordanFiniteOrder (heSymbol x) ↔ IsOfFinOrder x := by
  change (∃ n : ℕ, 0 < n ∧ heRiordanPow (heSymbol x) n = heRiordanOne ℓ) ↔
    ∃ n : ℕ, 0 < n ∧ x ^ n = 1
  simp only [← heSymbol_pow, ← heSymbol_one, heSymbol_injective.eq_iff]

private theorem heSymbol_conj {ℓ : ℕ} (x y : Coordinates ℓ) :
    heRiordanConjugate (heSymbol x) (heSymbol y) ↔ IsConj x y := by
  rw [isConj_iff]
  constructor
  · rintro ⟨c, hc, h⟩
    let z := heCoordinates c hc
    have hz : z * x = y * z := heSymbol_injective (by
      rw [heSymbol_mul, heSymbol_mul]
      exact h)
    refine ⟨z, ?_⟩
    simp [MulAut.conj_apply, hz, mul_assoc]
  · rintro ⟨z, hz⟩
    refine ⟨heSymbol z, heSymbol_valid z, ?_⟩
    have h := congrArg (fun t => t * z) hz
    rw [← heSymbol_mul, ← heSymbol_mul]
    apply congrArg heSymbol
    simpa [MulAut.conj_apply, mul_assoc] using h

theorem wishpool_solution : wishpool_target_prop := by
  intro ℓ hℓ
  letI : NeZero ℓ := ⟨by omega⟩
  let e : Coordinates ℓ ≃* ExponentialRaw ℓ := ExponentialRaw.coordinatesEquiv
  have result := RiordanPaper.question6_2 (ℓ := ℓ)
  have diagonalFinite (a : Fin (ℓ + 1) → ℂˣ) :
      heRiordanFiniteOrder (heRiordanDiagonal a) ↔ ∀ i, IsOfFinOrder (a i) := by
    rw [← heSymbol_diagonal, heSymbol_finite, ← result.2.2.1 a]
    exact ⟨fun h => e.toMonoidHom.isOfFinOrder h,
      fun h => by
        change IsOfFinOrder (e (Coordinates.diagonal a)) at h
        simpa only [e.symm_apply_apply] using e.symm.toMonoidHom.isOfFinOrder h⟩
  refine ⟨?_, diagonalFinite⟩
  · intro D hD hfin
    let x := heCoordinates D hD
    have h : IsOfFinOrder x := (heSymbol_finite x).mp hfin
    have hx : IsOfFinOrder (e x) := e.toMonoidHom.isOfFinOrder h
    obtain ⟨a, ha, hu⟩ := (result.2.1 (e x) hx).1
    have mapConj (b : Fin (ℓ + 1) → ℂˣ) :
        heRiordanConjugate D (heRiordanDiagonal b) ↔
          IsConj (e x) (RiordanPaper.diagonal b) := by
      change heRiordanConjugate (heSymbol x) _ ↔ _
      rw [← heSymbol_diagonal, heSymbol_conj]
      change IsConj x (Coordinates.diagonal b) ↔ IsConj (e x) (e (Coordinates.diagonal b))
      exact ⟨e.toMonoidHom.map_isConj,
        fun h => by simpa using e.symm.toMonoidHom.map_isConj h⟩
    refine ⟨a, ⟨(result.2.2.1 a).mp (ha.isOfFinOrder hx), (mapConj a).mpr ha⟩, ?_⟩
    intro b hb
    exact hu b ((mapConj b).mp hb.2)
