-- trureturing-ref: 2b497f97048f87961a3ce775aa2affc1a8adde4e
import Target
import D5.S3.Combinatorics.Riordan.Exponential.HeQuestionSixTwo

open PowerSeries RiordanInterleave
open RiordanAverage (Coordinates)

private theorem subst_eq_truncated (F H : PowerSeries ℂ) (hF : F.constantCoeff = 0) :
    H.subst F = heRiordanSubstitute F H := by
  ext n
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hF), heRiordanSubstitute, coeff_mk]
  simp only [smul_eq_mul]
  classical
  apply finsum_eq_finsetSum_of_support_subset
  intro j hj
  by_contra h
  have hnj : n < j := by simpa [Finset.mem_range, Nat.lt_succ_iff, not_le] using h
  have hzero : (F ^ j).coeff n = 0 :=
    coeff_of_lt_order n ((show (n : ℕ∞) < j by exact_mod_cast hnj).trans_le
      (le_order_pow_of_constantCoeff_eq_zero j hF))
  exact hj (by simp [hzero])

private def coordinatesToSymbols {ℓ : ℕ} (x : Coordinates ℓ) : HeRiordanSymbols ℓ :=
  (x.substitution, x.multiplier)

private def symbolsToCoordinates {ℓ : ℕ} (D : HeRiordanSymbols ℓ) (h : heRiordanValid D) :
    Coordinates ℓ :=
  ⟨D.1, D.2, h.1, h.2.1, h.2.2⟩

private theorem symbolsValid {ℓ : ℕ} (x : Coordinates ℓ) :
    heRiordanValid (coordinatesToSymbols x) :=
  ⟨x.substitution_zero, x.substitution_linear, x.multiplier_unit⟩

private theorem symbolsInjective {ℓ : ℕ} :
    Function.Injective (coordinatesToSymbols : Coordinates ℓ → HeRiordanSymbols ℓ) :=
  fun _ _ h => Coordinates.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

private theorem symbolsOne {ℓ : ℕ} :
    coordinatesToSymbols (1 : Coordinates ℓ) = heRiordanOne ℓ := rfl

private theorem symbolsMul {ℓ : ℕ} (x y : Coordinates ℓ) :
    coordinatesToSymbols (x * y) =
      heRiordanMul (coordinatesToSymbols x) (coordinatesToSymbols y) := by
  refine Prod.ext ?_ (funext fun r => ?_)
  · exact subst_eq_truncated x.substitution y.substitution x.substitution_zero
  · exact congrArg (x.multiplier r * ·)
      (subst_eq_truncated x.substitution (y.multiplier r) x.substitution_zero)

private theorem symbolsPow {ℓ : ℕ} (x : Coordinates ℓ) (n : ℕ) :
    coordinatesToSymbols (x ^ n) = heRiordanPow (coordinatesToSymbols x) n := by
  induction n with
  | zero => rw [pow_zero, heRiordanPow, symbolsOne]
  | succ n ih => rw [pow_succ, heRiordanPow, symbolsMul, ih]

private theorem symbolsFiniteOrder {ℓ : ℕ} (x : Coordinates ℓ) :
    heRiordanFiniteOrder (coordinatesToSymbols x) ↔ IsOfFinOrder x := by
  rw [isOfFinOrder_iff_pow_eq_one, heRiordanFiniteOrder]
  simp only [← symbolsPow, ← symbolsOne, symbolsInjective.eq_iff]

private theorem symbolsDiagonal {ℓ : ℕ} (a : Fin (ℓ + 1) → ℂˣ) :
    coordinatesToSymbols (Coordinates.diagonal a) = heRiordanDiagonal a :=
  Prod.ext (Coordinates.substitution_diagonal a)
    (funext (Coordinates.multiplier_diagonal a))

private theorem symbolsConjugate {ℓ : ℕ} (x y : Coordinates ℓ) :
    heRiordanConjugate (coordinatesToSymbols x) (coordinatesToSymbols y) ↔ IsConj x y := by
  rw [isConj_iff]
  constructor
  · rintro ⟨D, hD, h⟩
    let c := symbolsToCoordinates D hD
    have h' : heRiordanMul (coordinatesToSymbols c) (coordinatesToSymbols x) =
        heRiordanMul (coordinatesToSymbols y) (coordinatesToSymbols c) := h
    have hc : c * x = y * c := symbolsInjective (by simpa only [symbolsMul] using h')
    exact ⟨c, by rw [hc, mul_inv_cancel_right]⟩
  · rintro ⟨c, hc⟩
    have h : c * x = y * c := by rw [← hc, inv_mul_cancel_right]
    exact ⟨coordinatesToSymbols c, symbolsValid c, by
      rw [← symbolsMul, ← symbolsMul, h]⟩

private theorem finOrderThroughEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (x : G) : IsOfFinOrder (e x) ↔ IsOfFinOrder x := by
  exact Function.Injective.isOfFinOrder_iff (f := e.toMonoidHom) e.injective

theorem wishpool_solution : wishpool_target_prop := by
  intro ℓ hℓ
  let : NeZero ℓ := ⟨by omega⟩
  let e : Coordinates ℓ ≃* ExponentialRaw ℓ := ExponentialRaw.coordinatesEquiv
  have classification := (RiordanPaper.question6_2.{0} (ℓ := ℓ)).2.1
  have diagonalCriterion := (RiordanPaper.question6_2.{0} (ℓ := ℓ)).2.2.1
  refine ⟨?_, ?_⟩
  · intro D hD hFinite
    let x := symbolsToCoordinates D hD
    have hx : IsOfFinOrder (e x) :=
      (finOrderThroughEquiv e x).mpr ((symbolsFiniteOrder x).mp hFinite)
    obtain ⟨a, ha, unique⟩ := (classification (e x) hx).1
    have conjugacy (b : Fin (ℓ + 1) → ℂˣ) :
        heRiordanConjugate D (heRiordanDiagonal b) ↔ IsConj (e x) (RiordanPaper.diagonal b) := by
      change heRiordanConjugate (coordinatesToSymbols x) _ ↔ _
      rw [← symbolsDiagonal, symbolsConjugate]
      change IsConj x (Coordinates.diagonal b) ↔ IsConj (e x) (e (Coordinates.diagonal b))
      refine ⟨e.toMonoidHom.map_isConj, fun h => ?_⟩
      have ht := e.symm.toMonoidHom.map_isConj h
      change IsConj (e.symm (e x)) (e.symm (e (Coordinates.diagonal b))) at ht
      simpa only [e.symm_apply_apply] using ht
    exact ⟨a, ⟨(diagonalCriterion a).mp (ha.isOfFinOrder hx), (conjugacy a).mpr ha⟩,
      fun b hb => unique b ((conjugacy b).mp hb.2)⟩
  · intro a
    rw [← symbolsDiagonal, symbolsFiniteOrder, ← finOrderThroughEquiv e, ← diagonalCriterion a]
    rfl
