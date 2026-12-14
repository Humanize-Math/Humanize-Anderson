import FixedMass.PhysicalInverseLocal
import FixedMass.ScreeningMultiplication
import FixedMass.TerminalInverse

/-! Modified real-axis comparison from the actual terminal good event.
The nonreal inverse is the Borel compact-factor inverse on the same
Fourier domain as the terminal real inverse. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace FixedMass

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Borel inverse of the modified terminal operator at the positive
imaginary spectral shift. -/
def terminalShiftedInverse (m : ℝ) (hm : 0 < m) (σ : ℝ) (U : UnitTorusOperator) :
    UnitTorusOperator :=
  boundedPerturbedDomainInverse m hm (-U - Complex.I • localDamping σ 0 0)

theorem measurable_terminalShiftedInverse (m : ℝ) (hm : 0 < m) (σ : ℝ) :
    Measurable (terminalShiftedInverse m hm σ) :=
  (measurable_boundedPerturbedDomainInverse m hm).comp
    (continuous_neg.sub continuous_const).measurable

theorem measurable_terminalShiftedInverse_of_apply {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (σ : ℝ) (U : Ω → UnitTorusOperator) {M : ℝ}
    (hM : 0 ≤ M) (hBound : ∀ ω, ‖U ω‖ ≤ M)
    (hU : ∀ u, Measurable (fun ω ↦ U ω u)) :
    Measurable (fun ω ↦ terminalShiftedInverse m hm σ (U ω)) := by
  let D : UnitTorusOperator := Complex.I • localDamping σ 0 0
  let V (ω : Ω) : UnitTorusOperator := -U ω - D
  have hV (ω : Ω) : ‖V ω‖ ≤ M + ‖D‖ := by
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    simpa only [norm_neg] using hBound ω
  have hVm (u : UnitTorusL2) : Measurable (fun ω ↦ V ω u) := by
    change Measurable ((fun v : UnitTorusL2 ↦ -v - D u) ∘ fun ω ↦ U ω u)
    exact (continuous_neg.sub continuous_const).measurable.comp (hU u)
  have hComp := measurable_mul_bareGreen_of_apply V (add_nonneg hM (norm_nonneg _)) hV hVm m hm
  change Measurable (fun ω ↦ bareGreen m hm * Ring.inverse (1 + V ω * bareGreen m hm))
  exact (continuous_const.mul continuous_id).measurable.comp
    (measurable_unitTorusOperator_inverse.comp ((continuous_const.add continuous_id).measurable.comp hComp))

private theorem neg_inner_symmetric {U : UnitTorusOperator}
    (hU : ∀ x y, ⟪U x,y⟫_ℂ = ⟪x,U y⟫_ℂ) :
    ∀ x y, ⟪(-U) x,y⟫_ℂ = ⟪x,(-U) y⟫_ℂ := by
  intro x y
  simp only [ContinuousLinearMap.neg_apply, inner_neg_left, inner_neg_right, hU]

private theorem zero_inner_symmetric :
    ∀ x y : UnitTorusL2, ⟪(0 : UnitTorusOperator) x,y⟫_ℂ = ⟪x,(0 : UnitTorusOperator) y⟫_ℂ :=
  fun _ _ ↦ by simp

theorem terminalShiftedInverse_isDomainInverse (m : ℝ) (hm : 0 < m)
    {σ : ℝ} (hσ : 0 < σ) (U : UnitTorusOperator)
    (hU : ∀ x y, ⟪U x,y⟫_ℂ = ⟪x,U y⟫_ℂ) :
    IsDomainInverse (unScreenedOperator m U - ((σ : ℂ) * Complex.I) •
      (torusFreeDomain 1).subtype) (terminalShiftedInverse m hm σ U) := by
  have hInv := isDomainInverse_localDamped m hm (-U) 0 (neg_inner_symmetric hU)
    zero_inner_symmetric hσ (le_refl (0 : ℝ))
  have hOp : boundedPerturbedDomainOperator m (-U - Complex.I • localDamping σ 0 0) =
      unScreenedOperator m U - ((σ : ℂ) * Complex.I) • (torusFreeDomain 1).subtype := by
    ext u : 1
    change bareDomainOperator m u + ((-U) (u : UnitTorusL2) -
        Complex.I • localDamping σ 0 0 (u : UnitTorusL2)) =
      (bareDomainOperator m u - U (u : UnitTorusL2)) -
        ((σ : ℂ) * Complex.I) • (u : UnitTorusL2)
    simp only [localDamping, Complex.ofReal_zero, zero_smul, add_zero,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.neg_apply,
      smul_smul, mul_comm Complex.I]
    abel
  rw [hOp] at hInv
  exact hInv

private theorem terminalShiftedInverse_quadratic_im (m : ℝ) (hm : 0 < m)
    {σ : ℝ} (hσ : 0 < σ) (U : UnitTorusOperator) (hU : ∀ x y, ⟪U x,y⟫_ℂ = ⟪x,U y⟫_ℂ)
    (f : UnitTorusL2) : 0 ≤ (⟪f, terminalShiftedInverse m hm σ U f⟫_ℂ).im := by
  have hIm := localDampedDomainInverse_inner_im m hm (-U) 0 (neg_inner_symmetric hU)
    zero_inner_symmetric hσ (le_refl (0 : ℝ)) f
  change (⟪f, terminalShiftedInverse m hm σ U f⟫_ℂ).im = _ at hIm
  rw [hIm]
  positivity

private theorem unScreenedOperator_symmetric (m : ℝ) (U : UnitTorusOperator)
    (hU : ∀ x y, ⟪U x,y⟫_ℂ = ⟪x,U y⟫_ℂ) (u v : UnitTorusDomain) :
    ⟪unScreenedOperator m U u,(v : UnitTorusL2)⟫_ℂ =
      ⟪(u : UnitTorusL2),unScreenedOperator m U v⟫_ℂ := by
  change ⟪bareDomainOperator m u - U (u : UnitTorusL2), (v : UnitTorusL2)⟫_ℂ =
    ⟪(u : UnitTorusL2), bareDomainOperator m v - U (v : UnitTorusL2)⟫_ℂ
  rw [inner_sub_left, inner_sub_right, bareDomainOperator_inner_symmetric m u v, hU]

private theorem realDomainInverse_quadratic_im {A : UnitTorusDomain →ₗ[ℂ] UnitTorusL2}
    {R : UnitTorusOperator} (hR : IsDomainInverse A R)
    (hSym : ∀ u v : UnitTorusDomain, ⟪A u,(v : UnitTorusL2)⟫_ℂ = ⟪(u : UnitTorusL2),A v⟫_ℂ)
    (f : UnitTorusL2) : (⟪f,R f⟫_ℂ).im = 0 := by
  let u : UnitTorusDomain := ⟨R f,hR.inDomain f⟩
  have h := hSym u u
  have hu : A u = f := hR.apply_inverse f
  rw [hu] at h
  exact Complex.conj_eq_iff_im.mp
    ((inner_conj_symm (𝕜 := ℂ) (u : UnitTorusL2) f).trans h.symm)

/-- The Borel version of the restored terminal real inverse. -/
def terminalRealInverse (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (U : UnitTorusOperator) :
    UnitTorusOperator :=
  unScreenedInverse (screenedInverse m τ hm hτ U) (correctionRoot m τ hm hτ)

/-- Every genuine auxiliary real inverse on the terminal good event
equals the Borel version used in the modified boundary comparison. -/
theorem terminalRealInverse_eq_of_domainInverse {α m τ : ℝ}
    (hα : 0 ≤ α) (hαmax : α ≤ 1 / 2) (hm : 0 < m) (hτ : 0 < τ) (hmτ : τ * m ≤ 1)
    {U R : UnitTorusOperator} (hR : IsDomainInverse (unScreenedOperator m U) R)
    (hU : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hGood : let T := terminalSmoothing α τ hα hτ
      ‖T * effectivePotential (cutoffGreen m τ hm hτ) U * T‖ ≤ m / 4) :
    terminalRealInverse m τ hm hτ U = R :=
  (terminal_unScreenedInverse_isDomainInverse hα hαmax hm hτ hmτ hU hGood).unique hR

/-- The shifted inverse in the comparison is unique on the same domain. -/
theorem terminalShiftedInverse_eq_of_domainInverse (m : ℝ) (hm : 0 < m)
    {σ : ℝ} (hσ : 0 < σ) {U R : UnitTorusOperator}
    (hU : ∀ x y, ⟪U x,y⟫_ℂ = ⟪x,U y⟫_ℂ)
    (hR : IsDomainInverse (unScreenedOperator m U - ((σ : ℂ) * Complex.I) •
      (torusFreeDomain 1).subtype) R) :
    terminalShiftedInverse m hm σ U = R :=
  (terminalShiftedInverse_isDomainInverse m hm hσ U hU).unique hR

private theorem measurable_terminalScreenedInverse (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) :
    Measurable (screenedInverse m τ hm hτ) := by
  let K := cutoffGreen m τ hm hτ
  have hFactor : Continuous (fun U : UnitTorusOperator ↦ 1 - U * K) :=
    continuous_const.sub (continuous_id.mul continuous_const)
  have hLeftK : Continuous (fun A : UnitTorusOperator ↦ K * A) := continuous_const.mul continuous_id
  exact hLeftK.measurable.comp
    (measurable_unitTorusOperator_inverse.comp hFactor.measurable)

private theorem measurable_unScreenedInverse_fixedRoot (B : UnitTorusOperator) :
    Measurable (fun R : UnitTorusOperator ↦ unScreenedInverse R B) := by
  classical
  let good : Set UnitTorusOperator := {R | IsUnit (1 - B * R * B)}
  let V (R : UnitTorusOperator) := 1 - B * R * B
  have hRightB : Continuous (fun A : UnitTorusOperator ↦ A * B) := continuous_id.mul continuous_const
  have hInner : Continuous V :=
    continuous_const.sub ((continuous_const.mul continuous_id).mul continuous_const)
  have hGood : IsOpen good := (Units.isOpen (R := UnitTorusOperator)).preimage hInner
  have hInv : ContinuousOn (fun R ↦ Ring.inverse (V R)) good := by
    intro R hR
    obtain ⟨u, hu⟩ : IsUnit (V R) := hR
    have h := NormedRing.inverse_continuousAt u
    rw [hu] at h
    exact (h.comp hInner.continuousAt).continuousWithinAt
  have hC : ContinuousOn (fun R ↦ unScreenedInverse R B) good :=
    continuous_id.continuousOn.add
      (((hRightB.continuousOn.mul hInv).mul continuousOn_const).mul continuous_id.continuousOn)
  have hPiece := hC.measurable_piecewise (g := id) continuous_id.continuousOn hGood.measurableSet
  have hEq : good.piecewise (fun R ↦ unScreenedInverse R B) id = (fun R ↦ unScreenedInverse R B) := by
    funext R
    by_cases h : R ∈ good
    · exact piecewise_eq_of_mem good _ _ h
    · rw [piecewise_eq_of_not_mem good _ _ h, unScreenedInverse, Ring.inverse_non_unit _ h]
      simp
  rwa [hEq] at hPiece

theorem measurable_terminalRealInverse (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) :
    Measurable (terminalRealInverse m τ hm hτ) :=
  (measurable_unScreenedInverse_fixedRoot (correctionRoot m τ hm hτ)).comp
    (measurable_terminalScreenedInverse m τ hm hτ)

/-- The auxiliary real inverse of §9.3, set to zero outside the good event. -/
def terminalAuxiliaryInverse {Ω : Type*} (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ)
    (U : Ω → UnitTorusOperator) (E : Set Ω) : Ω → UnitTorusOperator := by
  classical
  exact E.piecewise (fun ω ↦ terminalRealInverse m τ hm hτ (U ω)) (fun _ ↦ 0)

theorem measurable_terminalAuxiliaryInverse {Ω : Type*} [MeasurableSpace Ω]
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) {U : Ω → UnitTorusOperator}
    (hU : Measurable U) {E : Set Ω} (hE : MeasurableSet E) :
    Measurable (terminalAuxiliaryInverse m τ hm hτ U E) := by
  classical
  exact ((measurable_terminalRealInverse m τ hm hτ).comp hU).piecewise hE measurable_const

theorem measurable_terminalAuxiliaryInverse_of_apply {Ω : Type*} [MeasurableSpace Ω]
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (U : Ω → UnitTorusOperator) {M : ℝ}
    (hM : 0 ≤ M) (hBound : ∀ ω, ‖U ω‖ ≤ M)
    (hU : ∀ u, Measurable (fun ω ↦ U ω u)) {E : Set Ω} (hE : MeasurableSet E) :
    Measurable (terminalAuxiliaryInverse m τ hm hτ U E) := by
  classical
  have hR := measurable_screenedInverse_of_apply U hM hBound hU m τ hm hτ
  exact ((measurable_unScreenedInverse_fixedRoot (correctionRoot m τ hm hτ)).comp hR).piecewise hE measurable_const

/-- Sum of the specified diagonal resolvent pairings. -/
def terminalTrace {I : Type*} (s : Finset I) (f : I → UnitTorusL2)
    (R : UnitTorusOperator) : ℂ :=
  ∑ i ∈ s, ⟪f i,R (f i)⟫_ℂ

theorem continuous_terminalTrace {I : Type*} (s : Finset I) (f : I → UnitTorusL2) :
    Continuous (terminalTrace s f) := by
  apply continuous_finset_sum s
  intro i _
  exact continuous_const.inner (ContinuousLinearMap.apply ℂ UnitTorusL2 (f i)).continuous

/-- The modified complex-phase error, estimated by the terminal real inverse
norm on the good event and twice the bad-event probability. An arbitrary
measurable real phase is shared by the two observations. -/
theorem norm_terminal_modified_boundary_sub_le
    {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (s : Finset I) (f : I → UnitTorusL2) (U : Ω → UnitTorusOperator) {M : ℝ}
    (hM : 0 ≤ M) (hBound : ∀ ω, ‖U ω‖ ≤ M) (hU : ∀ u, Measurable (fun ω ↦ U ω u))
    (hSym : ∀ ω x y, ⟪U ω x,y⟫_ℂ = ⟪x,U ω y⟫_ℂ)
    (offset : Ω → ℝ) (hOffset : Measurable offset)
    {α m τ D σ g : ℝ} (hα : 0 ≤ α) (hαmax : α ≤ 1 / 2)
    (hm : 0 < m) (hτ : 0 < τ) (hmτ : τ * m ≤ 1) (hD : 0 ≤ D)
    (hσ : 0 < σ) (hg : 0 < g) {E : Set Ω} (hE : MeasurableSet E)
    (hGood : ∀ ω ∈ E,
      let K := cutoffGreen m τ hm hτ
      let T := terminalSmoothing α τ hα hτ
      IsUnit (1 - U ω * K) ∧ ‖T * effectivePotential K (U ω) * T‖ ≤ m / 4 ∧
        ‖screenedInverse m τ hm hτ (U ω)‖ ≤ D * τ) :
    let R := terminalAuxiliaryInverse m τ hm hτ U E
    let S (ω : Ω) := terminalShiftedInverse m hm σ (U ω)
    let Q (ω : Ω) := Complex.exp ((g⁻¹ : ℂ) * terminalTrace s f (S ω) * Complex.I +
      (offset ω : ℂ) * Complex.I)
    let X (ω : Ω) := g⁻¹ * (terminalTrace s f (R ω)).re + offset ω
    ‖(∫ ω, Q ω ∂P) - testedCharacteristic P X 1‖ ≤
      g⁻¹ * (σ * (D * τ + 4 * D ^ 2 / m) ^ 2) * (∑ i ∈ s, ‖f i‖ ^ 2) +
        2 * (P Eᶜ).toReal := by
  classical
  let R := terminalAuxiliaryInverse m τ hm hτ U E
  let S (ω : Ω) := terminalShiftedInverse m hm σ (U ω)
  let Q (ω : Ω) := Complex.exp ((g⁻¹ : ℂ) * terminalTrace s f (S ω) * Complex.I +
    (offset ω : ℂ) * Complex.I)
  let X (ω : Ω) := g⁻¹ * (terminalTrace s f (R ω)).re + offset ω
  let Y (ω : Ω) := Complex.exp ((X ω : ℂ) * Complex.I)
  let e := g⁻¹ * (σ * (D * τ + 4 * D ^ 2 / m) ^ 2) * (∑ i ∈ s, ‖f i‖ ^ 2)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hQm : Measurable Q := by
    apply Complex.continuous_exp.measurable.comp
    exact ((measurable_const.mul ((continuous_terminalTrace s f).measurable.comp
      (measurable_terminalShiftedInverse_of_apply m hm σ U hM hBound hU))).mul measurable_const).add
      ((Complex.continuous_ofReal.measurable.comp hOffset).mul measurable_const)
  have hXm : Measurable X :=
    (measurable_const.mul (Complex.continuous_re.measurable.comp
      ((continuous_terminalTrace s f).measurable.comp
        (measurable_terminalAuxiliaryInverse_of_apply m τ hm hτ U hM hBound hU hE)))).add hOffset
  have hQ (ω : Ω) : ‖Q ω‖ ≤ 1 := by
    have hIm : 0 ≤ (terminalTrace s f (S ω)).im := by
      rw [terminalTrace, Complex.im_sum]
      exact Finset.sum_nonneg fun i _ ↦ terminalShiftedInverse_quadratic_im m hm hσ
        (U ω) (hSym ω) (f i)
    dsimp only [Q]
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    rw [← Complex.ofReal_inv]
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, one_mul, mul_one, zero_sub,
      neg_zero, add_zero]
    exact neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hg.le) hIm)
  have hY (ω : Ω) : ‖Y ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hGoodBound (ω : Ω) (hω : ω ∈ E) : ‖Q ω - Y ω‖ ≤ e := by
    obtain ⟨hUnit, hSmall, hCut⟩ := hGood ω hω
    have hInv := terminal_unScreenedInverse_isDomainInverse hα hαmax hm hτ hmτ hUnit hSmall
    have hRnorm := terminal_unScreenedInverse_norm_le hα hαmax hm hτ hmτ hUnit hSmall hD hCut
    have hShift := terminalShiftedInverse_isDomainInverse m hm hσ (U ω) (hSym ω)
    have hR : R ω = terminalRealInverse m τ hm hτ (U ω) :=
      piecewise_eq_of_mem E _ _ hω
    have hS := norm_verticalDomainInverse_phase_sub_le s f
      (unScreenedOperator_symmetric m (U ω) (hSym ω)) hInv hσ.le hg hShift
    have hRreal : ((terminalTrace s f (R ω)).re : ℂ) = terminalTrace s f (R ω) := by
      apply Complex.ext
      · simp
      · rw [hR, Complex.ofReal_im, terminalTrace, Complex.im_sum, Finset.sum_eq_zero]
        intro i _
        exact realDomainInverse_quadratic_im hInv
          (unScreenedOperator_symmetric m (U ω) (hSym ω)) (f i)
    change ‖Complex.exp ((g⁻¹ : ℂ) * terminalTrace s f (S ω) * Complex.I +
          (offset ω : ℂ) * Complex.I) -
        Complex.exp (((g⁻¹ * (terminalTrace s f (R ω)).re + offset ω : ℝ) : ℂ) * Complex.I)‖ ≤ e
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv, hRreal, add_mul,
      Complex.exp_add, Complex.exp_add, ← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hR]
    refine hS.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hRnorm _) hσ.le) (inv_nonneg.mpr hg.le))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hQi : Integrable Q P :=
    (integrable_const (1 : ℝ)).mono' hQm.aestronglyMeasurable (ae_of_all _ hQ)
  have hYi : Integrable Y P := (integrable_const (1 : ℝ)).mono'
    (unit_phase_lipschitz.continuous.measurable.comp hXm).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ (hY ω).le)
  have hInt : Integrable (fun ω ↦ Q ω - Y ω) P := hQi.sub hYi
  let B := Eᶜ.indicator (fun _ : Ω ↦ (2 : ℝ))
  have hBi : Integrable B P := (integrable_const (2 : ℝ)).integrableOn.integrable_indicator hE.compl
  have hBound (ω : Ω) : ‖Q ω - Y ω‖ ≤ e + B ω := by
    by_cases hω : ω ∈ E
    · simpa [B, hω] using hGoodBound ω hω
    · have h := (norm_sub_le (Q ω) (Y ω)).trans (add_le_add (hQ ω) (hY ω).le)
      simp only [B, indicator_of_mem (show ω ∈ Eᶜ from hω)]
      linarith
  change ‖(∫ ω, Q ω ∂P) - testedCharacteristic P X 1‖ ≤ e + 2 * (P Eᶜ).toReal
  rw [show testedCharacteristic P X 1 = ∫ ω, Y ω ∂P from by
    simp only [testedCharacteristic, one_mul, Y], ← integral_sub hQi hYi]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hInt.norm
    ((integrable_const e).add hBi) hBound).trans_eq ?_)
  change (∫ ω, e + B ω ∂P) = _
  rw [integral_add (integrable_const e) hBi, integral_const]
  change P.real univ • e + (∫ ω, Eᶜ.indicator (fun _ : Ω ↦ (2 : ℝ)) ω ∂P) = _
  rw [integral_indicator_const _ hE.compl]
  simp [measureReal_def, mul_comm]

/-- With the manuscript's height σ = g², terminal-good-event control and
a vanishing exceptional probability imply the modified boundary rate.
The terminal smoothing time may depend on the cutoff. -/
theorem tendsto_terminal_modified_boundary_sub_zero
    {Ω ι I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {l : Filter ι} (s : Finset I) (f : I → UnitTorusL2)
    (U : ι → Ω → UnitTorusOperator) (M : ι → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hBound : ∀ i ω, ‖U i ω‖ ≤ M i) (hU : ∀ i u, Measurable (fun ω ↦ U i ω u))
    (hSym : ∀ i ω x y, ⟪U i ω x,y⟫_ℂ = ⟪x,U i ω y⟫_ℂ)
    (offset : ι → Ω → ℝ) (hOffset : ∀ i, Measurable (offset i))
    {α m D : ℝ} (hα : 0 ≤ α) (hαmax : α ≤ 1 / 2) (hm : 0 < m) (hD : 0 ≤ D)
    (τ : ι → ℝ) (hτ : ∀ i, 0 < τ i) (hτm : ∀ᶠ i in l, τ i * m ≤ 1)
    (g : ι → ℝ) (hg : ∀ᶠ i in l, 0 < g i) (hg₀ : Tendsto g l (𝓝 0))
    (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (hBad : Tendsto (fun i ↦ (P (E i)ᶜ).toReal) l (𝓝 0))
    (hGood : ∀ᶠ i in l, ∀ ω ∈ E i,
      let K := cutoffGreen m (τ i) hm (hτ i)
      let T := terminalSmoothing α (τ i) hα (hτ i)
      IsUnit (1 - U i ω * K) ∧ ‖T * effectivePotential K (U i ω) * T‖ ≤ m / 4 ∧
        ‖screenedInverse m (τ i) hm (hτ i) (U i ω)‖ ≤ D * τ i) :
    let R (i : ι) := terminalAuxiliaryInverse m (τ i) hm (hτ i) (U i) (E i)
    let S (i : ι) (ω : Ω) := terminalShiftedInverse m hm ((g i) ^ 2) (U i ω)
    let Q (i : ι) (ω : Ω) := Complex.exp ((((g i)⁻¹ : ℝ) : ℂ) * terminalTrace s f (S i ω) *
      Complex.I + (offset i ω : ℂ) * Complex.I)
    let X (i : ι) (ω : Ω) := (g i)⁻¹ * (terminalTrace s f (R i ω)).re + offset i ω
    Tendsto (fun i ↦ ‖(∫ ω, Q i ω ∂P) - testedCharacteristic P (X i) 1‖) l (𝓝 0) := by
  let B := D / m + 4 * D ^ 2 / m
  let A := B ^ 2 * ∑ j ∈ s, ‖f j‖ ^ 2
  have hLim : Tendsto (fun i ↦ g i * A + 2 * (P (E i)ᶜ).toReal) l (𝓝 0) := by
    simpa only [zero_mul, mul_zero, add_zero] using (hg₀.mul_const A).add (hBad.const_mul 2)
  dsimp only
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hLim
  filter_upwards [hτm, hg, hGood] with i hmi hgi hGi
  have h := norm_terminal_modified_boundary_sub_le (P := P) s f (U i) (hM i) (hBound i) (hU i) (hSym i)
    (offset i) (hOffset i) hα hαmax hm (hτ i) hmi hD (sq_pos_of_pos hgi) hgi (hE i) hGi
  simp only [← Complex.ofReal_inv] at h
  refine h.trans ?_
  have hB : D * τ i + 4 * D ^ 2 / m ≤ B := by
    change D * τ i + 4 * D ^ 2 / m ≤ D / m + 4 * D ^ 2 / m
    rw [show D / m = D * (1 / m) by rw [div_eq_mul_inv, one_div]]
    exact add_le_add_right (mul_le_mul_of_nonneg_left ((le_div_iff₀ hm).mpr hmi) hD) _
  have hgMul : (g i)⁻¹ * (g i) ^ 2 = g i := by
    rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hgi.ne', one_mul]
  rw [← mul_assoc, hgMul]
  dsimp only [A]
  rw [← mul_assoc]
  have hN : 0 ≤ D * τ i + 4 * D ^ 2 / m :=
    add_nonneg (mul_nonneg hD (hτ i).le) (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hm.le)
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN hB 2) hgi.le)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) _

end
end FixedMass
