import FixedMass.PhysicalInitialProjectedCovarianceUniform
import FixedMass.PhysicalInitialProjectedMean
import FixedMass.PhysicalInitialCovarianceClockMass
import FixedMass.PhysicalInitialThirdDefect
import FixedMass.PhysicalCoupledGeometricRateScalars
import FixedMass.CovarianceClockReference

/-! Initial ordinary cumulants on the actual empty prefix, simultaneously
for every counterterm in the shooting band and every observation radius. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal Topology

noncomputable section
namespace FixedMass

local instance physicalInitialOrdinaryHierarchyUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 5500000 in
theorem UnitTorusMollifier.exists_eventually_physicalInitialOrdinaryHierarchy
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m δ α c B strength : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hc : 0 < c) (hB : 0 < B) (hSize : B*c^2 ≤ 1/8)
    (hStrength : 0 < strength)
    (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1)) :
    ∃ Zinit : ℝ, 0 ≤ Zinit ∧ ∀ {A : ℝ}, 0 ≤ A → ∀ {p : ℕ}, 36 ≤ p →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ ε in cutoffFilter,
      let r₀ := c*ε
      let L := logCutoff ε
      let g := coupling strength ε
      let Λ := C*(1+Real.log L)^p
      ∀ (hε : 0 < ε) (counterterm : ℝ),
      |counterterm| * r₀^2 ≤ A*g^2 →
      ∀ (q : Fin 0 → ScreeningRadius),
      let hr₀ := mul_pos hc hε
      let init := clampedScreeningInitial hB.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm init q
      let r (s : ℝ) := Real.exp s*r₀
      let hr (s : ℝ) := mul_pos (Real.exp_pos s) hr₀
      let ht (s : ℝ) := mul_pos hα (sq_pos_of_pos (hr s))
      let b {θ : ℝ} (hθ : 0 < θ) := physicalArityFullMass μ hθ (ordinaryEffectivePath hm r₀ U.operator 0) 2
      let F (k : ℕ) (T : ℝ) := physicalOrdinaryScheduleCumulant (r₀ := r₀) P hm (ht T) init L q k 0
      let F₁ (T : ℝ) (z : Fin 1 → UnitTorus) := F 1 T (Fin.cons 0 z ∘ physicalMeanEndpointOrder)
      let F₂ (T : ℝ) (z : Fin 3 → UnitTorus) := F 2 T (Fin.cons 0 z ∘ coarseCovarianceOrder)
      (∀ {θ : ℝ} (hθ : 0 < θ), ‖b hθ-(covarianceClockReference strength L 0 : ℂ)‖ ≤ Λ*g^3) ∧
      (∀ T, 0 ≤ T →
        aritySpatialScale (r T) 3*endpointAnchoredNorm (r T) 8 (F 3 T) ≤ ENNReal.ofReal ((Λ*g)^4) ∧
        aritySpatialScale (r T) 4*endpointAnchoredNorm (r T) 8 (F 4 T) ≤ ENNReal.ofReal ((Λ*g)^5) ∧
        ordinaryCumulantNorm 1 (r T) (removeCumulantDiagonal (α*(r T)^2) (F₁ T)) ≤ Λ*g^2 ∧
        ordinaryCumulantNorm 2 (r T) (removeCumulantDiagonal (α*(r T)^2) (F₂ T)) ≤ Zinit*g^2*Real.exp (-2*T) ∧
        ordinaryCumulantNorm 3 (r T) (physicalThirdDefectAtHeat μ (r₀ := r₀) hm
          (mul_pos hα (cutoffTime_pos hr₀ T)) U.operator 0) ≤ Λ*g^4*Real.exp (-2*T)) := by
  obtain ⟨Z,hZ,hCov⟩ := φ.eventually_physicalInitialProjectedCovarianceAtOutput_uniform W
    hm hδ hδsmall hα hc hB hSize hStrength
  obtain ⟨Y,hY,hMean⟩ := φ.exists_physicalInitialProjectedMean_le hm hδ hδsmall hα hc
  refine ⟨Z,hZ,?_⟩
  intro A hA p hp
  obtain ⟨I,hI,hMass⟩ := φ.exists_initialVariance_clockMass_error_le (P := P)
    hm hδ hδsmall hα hα₁ hc hB hA
  obtain ⟨I₃,hI₃,hThird⟩ := φ.exists_initialHigherAtOutput_le (P := P)
    hm hδ hδsmall hα hc hB hA (by decide : 3 ≤ 3) e₃
  obtain ⟨I₄,hI₄,hFourth⟩ := φ.exists_initialHigherAtOutput_le (P := P)
    hm hδ hδsmall hα hc hB hA (by decide : 3 ≤ 4) e₄
  obtain ⟨J,D,hJ,hD,hDefect⟩ := φ.exists_physicalInitialThirdDefect_le (P := P)
    hm hδ hδsmall hα hc hB hA
  obtain ⟨K₂,hK₂,hLog₂⟩ := eventually_logCoupling_le_logCutoff hStrength 20
  obtain ⟨K₃,hK₃,hLog₃⟩ := eventually_logCoupling_le_logCutoff hStrength 28
  obtain ⟨K₄,hK₄,hLog₄⟩ := eventually_logCoupling_le_logCutoff hStrength 36
  let C := 1+Z+Y*(1+A)^2+I*K₂+(I₃+J)*K₃+I₄*K₄+4*D
  have hC : 1 ≤ C := by
    dsimp only [C]
    linarith only [hZ,mul_nonneg hY (sq_nonneg (1+A)),mul_nonneg hI hK₂,
      mul_nonneg (add_nonneg hI₃ hJ) hK₃,mul_nonneg hI₄ hK₄,hD]
  refine ⟨C,hC,?_⟩
  have hgLim := coupling_tendsto_real_cutoff_zero strength
  have hDecay : ∀ᶠ ε in cutoffFilter,
      (I*K₂)*((1+Real.log (logCutoff ε))^20*coupling strength ε) ≤ 1 :=
    ((tendsto_logCutoff_power_mul_coupling strength 20).const_mul (I*K₂)).eventually_le_const
      (by norm_num : I*K₂*0 < 1)
  have he : Tendsto (fun ε : ℝ ↦ ε) cutoffFilter (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hrLim : Tendsto (fun ε : ℝ ↦ c*ε) cutoffFilter (𝓝 0) := by
    simpa only [mul_zero] using he.const_mul c
  have hπLim : Tendsto (fun ε : ℝ ↦ 2*Real.pi*(c*ε)) cutoffFilter (𝓝 0) := by
    simpa only [mul_zero] using hrLim.const_mul (2*Real.pi)
  have hTimeLim : Tendsto (fun ε : ℝ ↦ 4*(α*(c*ε)^2)) cutoffFilter (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using ((hrLim.pow 2).const_mul α).const_mul 4
  have hClearLim : Tendsto (fun ε : ℝ ↦ ε*(2*(φ.radius+3))) cutoffFilter (𝓝 0) := by
    simpa only [zero_mul] using he.mul_const (2*(φ.radius+3))
  have hSmallLim : Tendsto (fun ε ↦ A*(coupling strength ε)^2) cutoffFilter (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using (hgLim.pow 2).const_mul A
  filter_upwards [hLog₂,hLog₃,hLog₄,hCov hA,hDecay,
    tendsto_logCutoff_atTop.eventually_ge_atTop (1:ℝ),
    he.eventually (Iio_mem_nhds zero_lt_one),hClearLim.eventually (Iio_mem_nhds zero_lt_one),
    hgLim.eventually_le_const zero_lt_one,hSmallLim.eventually_le_const (by norm_num : (0:ℝ) < 1/8),
    hrLim.eventually_le_const zero_lt_one,hπLim.eventually_le_const zero_lt_one,
    hTimeLim.eventually_le_const zero_lt_one]
    with ε hL₂ hL₃ hL₄ hCovε hDecayε hL hε₁ hClear hg₁ hSmallε hr₁ hπ hTime
  intro r₀ L g Λ hε counterterm hTerm q hr₀ init μ U r hr ht b F F₁ F₂
  have hq : q = Fin.elim0 := Subsingleton.elim _ _
  subst q
  have hTerm' : r₀^2 * |counterterm| ≤ A*g^2 := by rwa [mul_comm]
  have hSmall := hTerm.trans hSmallε
  have hg : 0 < g := div_pos hStrength (Real.sqrt_pos.mpr (logCutoff_pos hε hε₁))
  let l := 1+Real.log L
  have hl : 1 ≤ l := by dsimp only [l]; linarith only [Real.log_nonneg hL]
  have hΛ : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hl)
  have hCoeffs : Z ≤ C ∧ Y*(1+A)^2 ≤ C ∧ I*K₂ ≤ C ∧ I₃*K₃ ≤ C ∧ I₄*K₄ ≤ C ∧ J*K₃+4*D ≤ C := by
    have h₁ := mul_nonneg hY (sq_nonneg (1+A))
    have h₂ := mul_nonneg hI hK₂
    have h₃ := mul_nonneg hI₃ hK₃
    have h₄ := mul_nonneg hI₄ hK₄
    have h₅ := mul_nonneg hJ hK₃
    dsimp only [C]
    rw [add_mul]
    repeat' constructor
    all_goals linarith only [hZ,hD,h₁,h₂,h₃,h₄,h₅]
  obtain ⟨hZC,hYC,hIC,hI₃C,hI₄C,hJC⟩ := hCoeffs
  have hCΛ : C ≤ Λ := le_mul_of_one_le_right (zero_le_one.trans hC) (one_le_pow₀ hl)
  have hConst {a : ℝ} (ha : a ≤ C) {k : ℕ} (hk : k ≤ p) : a*l^k ≤ Λ :=
    mul_le_mul ha (pow_le_pow_right₀ hl hk) (pow_nonneg (zero_le_one.trans hl) _) (zero_le_one.trans hC)
  have hRef : (covarianceClockReference strength L 0 : ℂ) = (g:ℂ)^2 := by
    rw [covarianceClockReference_zero]
    exact_mod_cast (coupling_sq_eq_of_logCutoff_nonneg (zero_le_one.trans hL)).symm
  have hMass' {θ : ℝ} (hθ : 0 < θ) : ‖b hθ-(g:ℂ)^2‖ ≤ I*(1-Real.log g)^20*g^3 :=
    hMass W hε hε₁ hStrength hClear hg₁ hSize hSmall hTerm' hr₁ hπ hTime hθ
  have hMassNorm {θ : ℝ} (hθ : 0 < θ) : ‖b hθ‖ ≤ 2*g^2 := by
    have hErr : I*(1-Real.log g)^20*g ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL₂ hI) hg.le
      exact hh.trans ((by ring : I*(K₂*l^20)*g = (I*K₂)*(l^20*g)).le.trans hDecayε)
    have hErr' : I*(1-Real.log g)^20*g^3 ≤ g^2 :=
      (by ring : I*(1-Real.log g)^20*g^3 = (I*(1-Real.log g)^20*g)*g^2).le.trans
        ((mul_le_mul_of_nonneg_right hErr (sq_nonneg g)).trans_eq (one_mul _))
    have hN : ‖b hθ‖ ≤ ‖b hθ-(g:ℂ)^2‖+‖(g:ℂ)^2‖ := by
      calc
        ‖b hθ‖ = ‖(b hθ-(g:ℂ)^2)+(g:ℂ)^2‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg hg.le] at hN
    exact hN.trans ((add_le_add_right ((hMass' hθ).trans hErr') _).trans_eq (by ring))
  constructor
  · intro θ hθ
    rw [hRef]
    have hBound : I*(1-Real.log g)^20 ≤ Λ :=
      (mul_le_mul_of_nonneg_left hL₂ hI).trans
        ((mul_assoc I K₂ (l^20)).symm.le.trans (hConst hIC (by omega)))
    exact (hMass' hθ).trans (mul_le_mul_of_nonneg_right hBound (pow_nonneg hg.le _))
  intro T hT
  have hrT : r₀ ≤ r T := le_mul_of_one_le_left hr₀.le (Real.one_le_exp_iff.mpr hT)
  have h3 := hThird W hε (hr T) hε₁ hStrength hClear hg₁ hSize hSmall hTerm' hr₁ hπ hTime hrT
  have h4 := hFourth W hε (hr T) hε₁ hStrength hClear hg₁ hSize hSmall hTerm' hr₁ hπ hTime hrT
  have hΛPow {k : ℕ} (hk : 1 ≤ k) : Λ ≤ Λ^k :=
    (pow_one Λ).symm.le.trans (pow_le_pow_right₀ hΛ hk)
  refine ⟨h3.trans (ENNReal.ofReal_le_ofReal ?_),h4.trans (ENNReal.ofReal_le_ofReal ?_),?_,?_,?_⟩
  · change I₃*(1-Real.log g)^28*g^4 ≤ (Λ*g)^4
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hL₃ hI₃).trans
      ((mul_assoc I₃ K₃ (l^28)).symm.le.trans ((hConst hI₃C (by omega)).trans (hΛPow (by decide))))) (pow_nonneg hg.le _)
  · change I₄*(1-Real.log g)^36*g^5 ≤ (Λ*g)^5
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hL₄ hI₄).trans
      ((mul_assoc I₄ K₄ (l^36)).symm.le.trans ((hConst hI₄C hp).trans (hΛPow (by decide))))) (pow_nonneg hg.le _)
  · have hh := hMean W hB.le hε hStrength hε₁ hClear hSize hSmall hr₁ hπ hTime hrT
    refine hh.trans ?_
    have hSum : g+r₀^2 * |counterterm| ≤ (1+A)*g :=
      (add_le_add_left (hTerm'.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hg.le hg₁ (by decide : (1:ℕ) ≤ 2)) hA)) _).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hSum 2) hY).trans
      ((by ring : Y*((1+A)*g)^2 = (Y*(1+A)^2)*g^2).le.trans
        (mul_le_mul_of_nonneg_right (hYC.trans hCΛ) (sq_nonneg _)))
  · have hh := hCovε hε counterterm hTerm hrT
    refine hh.trans_eq ?_
    have h : (r₀/r T)^2 = Real.exp (-2*T) := by
      change (r₀/(Real.exp T*r₀))^2 = _
      rw [mul_comm (Real.exp T),div_mul_cancel_left₀ hr₀.ne',← Real.exp_neg,← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h]
    ring
  · have hh := hDefect W hε hε₁ hStrength hClear hg₁ hSize hSmall hTerm' hr₁ hπ hTime hT
    let hT' := mul_pos hα (cutoffTime_pos hr₀ T)
    have hB := pow_le_pow_left₀ (norm_nonneg _) (hMassNorm hT') 2
    have hLead := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL₃ hJ) (pow_nonneg hg.le 4)
    refine hh.trans (mul_le_mul_of_nonneg_right ((add_le_add hLead (mul_le_mul_of_nonneg_left hB hD)).trans ?_)
      (Real.exp_pos _).le)
    have hEq : J*(K₃*l^28)*g^4+D*(2*g^2)^2 = (J*K₃*l^28+4*D)*g^4 := by ring
    rw [hEq]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hg.le _)
    exact (add_le_add_left (le_mul_of_one_le_right (by positivity : 0 ≤ 4*D) (one_le_pow₀ hl)) _).trans
      ((add_mul _ _ _).symm.le.trans (hConst hJC (by omega)))

end FixedMass
