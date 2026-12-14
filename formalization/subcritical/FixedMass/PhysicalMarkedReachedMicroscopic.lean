import FixedMass.PhysicalMarkedMicroscopicStartTail
import FixedMass.PhysicalMarkedSameSampleLaw

/-! At the microscopic start the true empty-prefix tensor tail remains
the identical centered test when pulled back to a reached sample. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalMarkedReachedMicroUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3700000 in
set_option maxRecDepth 3500 in
theorem exists_physicalMarked_reached_microscopic_start
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c J K Aclip strength : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4)
    (hα : 0 < α) (hc : 0 < c) (hJ : 0 < J) (hK : 0 < K) (hAclip : 0 ≤ Aclip) (hStrength : 0 < strength)
    (φ : UnitTorusMollifier) (WN : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {N : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius)
    (ε R clamp C₀ stop : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n) (hR : ∀ n, 0 < R n) (hClamp : ∀ n, 0 ≤ clamp n)
    (w : ℕ → I → ℝ) (f k : ℕ → I → C(UnitTorus, ℝ)) :
    let L (n : ℕ) := logCutoff (ε n)
    let ρ (n : ℕ) := c*ε n
    let U n := clampedScreeningInitial (hClamp n) strength (ε n) (C₀ n)
      (φ.sample WN (ε n)) (φ.measurable_sample WN (ε n))
    let M n := physicalScreeningProductLaw P (L n) (q n)
    let t (n : ℕ) (_ : I) := α*cutoffTime (ρ n) (stop n)
    let ht (n : ℕ) (_ : I) := (mul_pos hα (cutoffTime_pos (mul_pos hc (hε n)) (stop n))).le
    let test n := physicalMixedHeatTensorFunctional (w n) (f n) (k n) (t n) (t n) (ht n) (ht n)
    let pStart n p := test n (effectiveMarked (cutoffGreenLog m hm (ρ n) 0)
      ((physicalScreeningOnSchedulePrefix m hm (U n) (q n) (Nat.zero_le (N n))).operator p))
    let ψ n := physicalResidualTensorTest (w n) (f n) (k n) (t n) (t n) (α*(ρ n)^2)
    Tendsto L atTop atTop → Tendsto (fun n => ρ n/R n) atTop (𝓝[>] (0:ℝ)) →
    (∀ᶠ n in atTop, (L n)^(-(20:ℝ)) ≤ ρ n/R n) →
    (∀ᶠ n in atTop, ε n < 1 ∧ ε n*(2*(φ.radius+3)) < 1 ∧ clamp n*c^2 ≤ 1/8 ∧
      |C₀ n| * (ρ n)^2 ≤ 1/8 ∧ |C₀ n| * (ρ n)^2 ≤ Aclip*coupling strength (ε n)^2 ∧
      ρ n ≤ R n ∧ ρ n ≤ 1/2 ∧ 2*Real.pi*ρ n ≤ 1 ∧ 4*(α*(ρ n)^2) ≤ 1) →
    (∀ᶠ n in atTop, 0 ≤ stop n) →
    (∀ᶠ n in atTop, ∀ x y, ‖ψ n (x,y)‖ ≤ K/(R n)^4*coarsePolynomialWeight (R n) x) →
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      M n {p | E n < ‖centeredKernelStatistic (M n) (pStart n) p‖} ≤ ENNReal.ofReal (Real.exp (-(J*L n))) := by
  intro L ρ U M t ht test pStart ψ hL hRel hLower hGeo hStop hΨ
  obtain ⟨E,hE,hTail⟩ := exists_eventually_measure_physicalMarked_microscopic_state_tail (P := P)
    hm hδ hδsmall hα hc hJ hK hAclip hStrength zero_lt_one φ WN ε R clamp C₀ hε hR hClamp ψ
    hL hRel (by simpa only [one_mul] using hLower) hGeo hΨ
  refine ⟨E,hE,?_⟩
  filter_upwards [hTail,hStop] with n hn hs
  let q₀ : Fin 0 → ScreeningRadius := Fin.elim0
  have hq : q n ∘ Fin.castLE (Nat.zero_le (N n)) = q₀ := by
    funext p
    exact Fin.elim0 p
  let μ := physicalScreeningProductLaw P (L n) q₀
  let U₀ := physicalScreeningOnProduct m hm (U n) q₀
  let hρ := mul_pos hc (hε n)
  let V := physicalMarkedStateCellPairing hm hρ hα U₀ (ψ n) univ
  let g := screeningPrefixView (Ω := Ω) (Nat.zero_le (N n))
  have hg : MeasurePreserving g (M n) μ := by
    change MeasurePreserving g (M n) (physicalScreeningProductLaw P (L n) q₀)
    rw [← hq]
    exact measurePreserving_screeningPrefixView P (L n) (Nat.zero_le (N n)) (q n)
  have hV : Measurable V := measurable_physicalMarkedStateCellPairing hm hρ hα U₀ (ψ n) univ
  have hTime : cutoffTime (ρ n) 0 = (ρ n)^2 := by rw [cutoffTime_eq_logRadius_sq,Real.exp_zero,mul_one]
  have hST (l : I) : α*(ρ n)^2 ≤ t n l := by
    rw [← hTime]
    exact mul_le_mul_of_nonneg_left (monotone_cutoffTime (ρ n) hs) hα.le
  have hEq : pStart n = V ∘ g := by
    funext p
    have h := physicalMarkedStateCellPairing_residualTensor_univ_eq hm hρ hα U₀ (g p)
      (w n) (f n) (k n) (t n) (t n) hST hST
    have hGreen : cutoffGreenLog m hm (ρ n) 0 = cutoffGreen m ((ρ n)^2) hm (pow_pos hρ 2) :=
      cutoffGreenLog_eq_of_radius hm hρ hρ (by rw [Real.exp_zero,mul_one])
    simpa only [pStart,test,V,ψ,U₀,Function.comp_apply,hGreen,physicalScreeningOnSchedulePrefix_operator,hq] using h.symm
  have hCent (p) : centeredKernelStatistic (M n) (pStart n) p = centeredKernelStatistic μ V (g p) := by
    rw [hEq,centeredKernelStatistic_comp_measurePreserving hg V hV p]
  have hMeas : MeasurableSet {p | E n < |centeredKernelStatistic μ V p|} :=
    measurableSet_lt measurable_const (hV.sub_const _).abs
  have hSet : {p | E n < ‖centeredKernelStatistic (M n) (pStart n) p‖} =
      g ⁻¹' {p | E n < |centeredKernelStatistic μ V p|} := by
    ext p
    simp only [Set.mem_setOf_eq,Set.mem_preimage,hCent,Real.norm_eq_abs]
  rw [hSet,hg.measure_preimage hMeas.nullMeasurableSet]
  exact hn

end FixedMass
