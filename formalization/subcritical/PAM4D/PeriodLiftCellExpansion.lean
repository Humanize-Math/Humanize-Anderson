import PAM4D.PeriodLiftWeightedTest
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space

/-! Expand the literal weighted periodic pairing in an orthonormal
Fourier basis of a physical fundamental cell. -/

open Function MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate SchwartzMap

noncomputable section

namespace PAM4D

abbrev periodLiftCellMeasure {n : ℕ} (L : ℝ) : Measure (Coordinates n) :=
  (volume : Measure (Coordinates n)).restrict (periodCell L)

theorem periodLift_pairing_tsum_of_hilbertBasis {n : ℕ} {L : ℝ} (hL : 1 ≤ L)
    {F : Coordinates n → ℂ} (hF : Measurable F)
    (hp : ∀ x (m : Grid n), F (x + gridPoint L m) = F x)
    {M : ℝ} (hM : ∀ x, ‖F x‖ ≤ M)
    (η : 𝓢(Coordinates n, ℂ)) (u : Coordinates n)
    (b : HilbertBasis (Grid n) ℂ (Lp ℂ 2 (periodLiftCellMeasure (n := n) L)))
    (hb : ∀ k, ((b k : Lp ℂ 2 (periodLiftCellMeasure (n := n) L)) : Coordinates n → ℂ)
      =ᵐ[periodLiftCellMeasure L] fun x =>
        (Real.sqrt (L⁻¹ ^ n) : ℂ) * periodLiftCharacter (gridPoint (2*Real.pi/L) k) x) :
    ∃ hF₂ : MemLp F 2 (periodLiftCellMeasure L),
      HasSum (fun k : Grid n =>
        (Real.sqrt (L⁻¹ ^ n) : ℂ) * periodLiftSpatialFourier η (gridPoint (2*Real.pi/L) k - u) *
          b.repr (hF₂.toLp F) k)
      (∫ x, periodLiftCharacter (-u) x * η x * F x) := by
  have hL₀ : 0 < L := by linarith
  haveI : IsFiniteMeasure (periodLiftCellMeasure (n := n) L) :=
    ⟨by rw [Measure.restrict_apply_univ, periodCell_volume hL₀]; exact ENNReal.ofReal_lt_top⟩
  have hF₂ : MemLp F 2 (periodLiftCellMeasure L) :=
    MemLp.of_bound hF.aestronglyMeasurable M (.of_forall hM)
  let ψ := periodLiftUnfoldedTest L η u
  let X (x : Coordinates n) := conj (ψ x)
  obtain ⟨C,_,hC⟩ := periodLiftUnfoldedTest_schwartz_bound η
  obtain ⟨hψ,hBound⟩ := hC L hL u
  have hX₂ : MemLp X 2 (periodLiftCellMeasure L) := by
    apply MemLp.of_bound (Complex.continuous_conj.measurable.comp hψ).aestronglyMeasurable C
    filter_upwards with x
    change ‖conj (ψ x)‖ ≤ C
    simpa only [Complex.norm_conj] using hBound x
  let f := hF₂.toLp F
  let x := hX₂.toLp X
  have hInner : ⟪x,f⟫_ℂ = ∫ y in periodCell L, ψ y * F y := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hX₂.coeFn_toLp, hF₂.coeFn_toLp] with y hy₁ hy₂
    rw [show x y = X y from hy₁, show f y = F y from hy₂, RCLike.inner_apply']
    simp [X]
  have hCoeff (k : Grid n) : ⟪x,b k⟫_ℂ =
      (Real.sqrt (L⁻¹ ^ n) : ℂ) * periodLiftSpatialFourier η (gridPoint (2*Real.pi/L) k - u) := by
    rw [← periodLift_unfoldedTest_character_coeff hL₀ η.continuous.measurable η.integrable u k, L2.inner_def,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hX₂.coeFn_toLp, hb k] with y hy₁ hy₂
    rw [show x y = X y from hy₁, hy₂, RCLike.inner_apply']
    simp only [X, Complex.conj_conj, ψ]
    ring
  refine ⟨hF₂,?_⟩
  have hSum := b.hasSum_inner_mul_inner x f
  rw [hInner, ← periodLift_pairing_eq_cell hL₀ hF η.continuous.measurable hp hM η.integrable u] at hSum
  simpa only [hCoeff, ← b.repr_apply_apply] using hSum

end PAM4D
