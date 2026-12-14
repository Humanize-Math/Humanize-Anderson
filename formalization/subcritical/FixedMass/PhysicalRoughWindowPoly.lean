import FixedMass.PhysicalRoughRegionalAverage
import FixedMass.PhysicalRoughAllMoments
import FixedMass.PhysicalNonlinearMeshColour
import FixedMass.RareRoughWindowConcentration
import FixedMass.RoughIntegralMoments

/-! Finite-window squared rough suprema on the actual Gaussian–Poisson prefix. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalScreeningRoughCell {Ω : Type*} [MeasurableSpace Ω]
    {m α ρ : ℝ} (hm : 0 < m) (hα : 0 < α) (hρ : 0 < ρ)
    (U : ScreeningPotentialSection Ω) (z : UnitTorus) (ω : Ω) : ℝ :=
  physicalRoughKernelSupremum (mul_pos hα (sq_pos_of_pos hρ)) ρ
    (effectivePotential (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator ω)) z

theorem measurable_physicalScreeningRoughCell {Ω : Type*} [MeasurableSpace Ω]
    {m α ρ : ℝ} (hm : 0 < m) (hα : 0 < α) (hρ : 0 < ρ)
    (U : ScreeningPotentialSection Ω) (z : UnitTorus) :
    Measurable (physicalScreeningRoughCell hm hα hρ U z) :=
  measurable_physicalRoughKernelSupremum (mul_pos hα (sq_pos_of_pos hρ)) hρ _
    (measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      m (ρ^2) hm (pow_pos hρ 2)) z

theorem measurableSet_physicalScreeningRoughCell_square_sum_gt {Ω I : Type*} [MeasurableSpace Ω]
    {m α ρ : ℝ} (hm : 0 < m) (hα : 0 < α) (hρ : 0 < ρ)
    (U : ScreeningPotentialSection Ω) (z : I → UnitTorus) (J : Finset I) (C : ℝ) :
    MeasurableSet {ω | C < ∑ i ∈ J, (physicalScreeningRoughCell hm hα hρ U (z i) ω)^2} :=
  measurableSet_lt measurable_const (Finset.measurable_sum J fun i _ =>
    (measurable_physicalScreeningRoughCell hm hα hρ U (z i)).pow_const 2)

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 3000 in
theorem exists_measure_physicalScreeningRoughWindow_square_gt_le
    {m δ α c A z₁ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hc : 0 < c)
    (hA : 1 ≤ A) (hz₁ : 0 < z₁) :
    ∃ B₀ γ a : ℝ, 0 ≤ B₀ ∧ 0 < γ ∧ 0 < a ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {N n b : ℕ},
      0 < N → ∀ (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {B ε ρ R M L z₀ : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hρ : 0 < ρ),
      0 < L → 0 ≤ z₀ → z₀ ≤ z₁ → ρ ≤ 1 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 →
      ρ ≤ R/(64*Real.pi) → 0 ≤ M → 2*(M+ε*φ.radius) ≤ (b:ℝ)/(N:ℝ) →
      ∀ (strength C₀ : ℝ) (q : Fin n → ScreeningRadius), R+screeningScheduleInputReach q ≤ M →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hB strength ε C₀ (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hρ δ (U.operator p)) →
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
      let V := fun p ↦ effectivePotential K (U.operator p)
      (∀ (x : UnitTorus) (z : ℝ), z ∈ Icc z₀ z₁ → μ (physicalRoughKernelGood ht ρ z V x)ᶜ ≤
        ENNReal.ofReal (A*Real.exp (-(c*L*z^2)))) →
      ∀ (J : Finset (Fin 4 → Fin N)) (H : ℝ),
      let e := B₀*Real.exp (-(γ*(R/ρ)))
      let palette := (((2*b+1)^4 : ℕ) : ℝ)
      μ.real {p | 3*(palette*H+(16*z₀^2+e^2)*(J.card : ℝ)) <
        ∑ i ∈ J, (physicalScreeningRoughCell hm hα hρ U (unitCoarseGridCentre N i) p)^2} ≤
      palette*(1+2*Real.exp 1)^J.card*Real.exp (-(a*L*H)) := by
  obtain ⟨B₀,γ,hB₀,hγ,hLocal⟩ := exists_regionalPhysicalRoughSupremumAverage_error_and_moments hm hδ hα
  obtain ⟨C,hC,hMom⟩ := exists_screenedRoughKernelSupremum_all_moments hm hδ hα hc hA hz₁
  let a := Real.log 2/(64*C^2)
  have ha : 0 < a := div_pos (Real.log_pos one_lt_two) (by positivity)
  refine ⟨B₀,γ,a,hB₀,hγ,ha,?_⟩
  intro Ω _ P _ N n b hN φ W B ε ρ R M L z₀ hB hε hρ hL hz₀ hzUpper h₁ hπ hTime hRadius hM hColour
    strength C₀ q hReach μ U hGap ht K V hTail J H e palette
  let I := Fin 4 → Fin N
  let Pal := Fin ((2*b+1)^4)
  let centre := unitCoarseGridCentre N
  let reads (i : I) := Metric.closedBall (centre i) M
  let gauss (i : I) := Metric.closedBall (centre i) (M+ε*φ.radius)
  let marks (i : I) (_ : Fin n) := reads i
  letI (i : I) : Nonempty (reads i) := ⟨⟨centre i,Metric.mem_closedBall_self hM⟩⟩
  let input (i : I) := screeningRegionalInput φ W hε (reads i) (gauss i)
    Metric.isClosed_closedBall.measurableSet (marks i)
  let avg (i : I) := regionalPhysicalRoughSupremumAverage φ W hm hB hε hα hρ strength C₀ L q
    (reads i) (gauss i) Metric.isClosed_closedBall.measurableSet (marks i)
    (fun _ => Metric.isClosed_closedBall.measurableSet) (centre i)
  let Z (i : I) := avg i ∘ input i
  let X (i : I) := physicalScreeningRoughCell hm hα hρ U (centre i)
  obtain ⟨colour,hInd⟩ := exists_iIndepFun_physicalMeshInput_subset_colour hN b hε φ W L q hColour marks
    (fun _ _ => Metric.isClosed_closedBall.measurableSet) (fun _ _ => Metric.closedBall_subset_closedBall
      (le_add_of_nonneg_right (mul_nonneg hε.le φ.radius_nonneg)))
  have havg (i : I) : Measurable (avg i) :=
    measurable_regionalPhysicalRoughSupremumAverage φ W hm hB hε hα hρ strength C₀ L q
      (reads i) (gauss i) Metric.isClosed_closedBall.measurableSet (marks i)
      (fun _ => Metric.isClosed_closedBall.measurableSet) (centre i)
  have hZ (i : I) : Measurable (Z i) := (havg i).comp
    (measurable_screeningRegionalInput φ W hε (reads i) (gauss i) Metric.isClosed_closedBall.measurableSet
      (marks i) (fun _ => Metric.isClosed_closedBall.measurableSet))
  have hZInd (j : Pal) : iIndepFun (fun i : {i // colour i = j} => Z i.1) μ :=
    (hInd j).comp (fun i : {i // colour i = j} => avg i.1) (fun i => havg i.1)
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have hLocal' (i : I) : (∀ᵐ p ∂μ, |X i p-Z i p| ≤ e) ∧ ∀ k : ℕ,
      Integrable (fun p ↦ |X i p|^k) μ ∧ Integrable (fun p ↦ |Z i p|^k) μ ∧
        (∫ p, |Z i p|^k ∂μ) ≤ ∫ p, |X i p|^k ∂μ := by
    exact hLocal φ W hB hε hρ h₁ hπ hTime hRadius strength C₀ L q (centre i) hReach
      (gauss i) Metric.isClosed_closedBall.measurableSet Subset.rfl (marks i)
      (fun _ => Metric.isClosed_closedBall.measurableSet) (fun _ => Subset.rfl) hGap
  let K₀ := C/Real.sqrt L
  have hK₀ : 0 < K₀ := div_pos hC (Real.sqrt_pos.2 hL)
  have hMom' (i : I) (p : ℕ) (hp : 0 < p) :
      eLpNorm (Z i) p μ ≤ ENNReal.ofReal (z₀+K₀*Real.sqrt p) := by
    have hB₀ : 0 ≤ z₀+K₀*Real.sqrt p := by positivity
    obtain ⟨hIX,hIZ,hCompare⟩ := (hLocal' i).2 p
    have hNorm' (f : (Ω × (Fin n → UnitTorusCandidate)) → ℝ) :
        eLpNorm (fun w => |f w|) p μ = eLpNorm f p μ := by
      simpa only [Real.norm_eq_abs] using (eLpNorm_norm (p := (p:ℝ≥0∞)) (μ := μ) f)
    have hBound := hMom μ hL hz₀ hzUpper hρ h₁ hπ hTime U hGap hTail (centre i) p hp
    change eLpNorm (X i) p μ ≤ _ at hBound
    rw [show z₀ + C * Real.sqrt (p:ℝ) / Real.sqrt L = z₀+K₀*Real.sqrt p by
      dsimp only [K₀]; ring] at hBound
    have h1 := (eLpNorm_nonneg_nat_le_iff μ (fun w => abs_nonneg (X i w)) hB₀ hp hIX).1
      ((hNorm' (X i)).le.trans hBound)
    exact (hNorm' (Z i)).ge.trans
      ((eLpNorm_nonneg_nat_le_iff μ (fun w => abs_nonneg (Z i w)) hB₀ hp hIZ).2 (hCompare.trans h1))
  have hMain := measureReal_rareRough_window_square_sum_gt_le J colour X Z hZ hZInd hz₀ hK₀ he
    (fun i => (hLocal' i).1) hMom' (H := H)
  simpa only [Pal,Fintype.card_fin,palette,X,K₀,rareRoughSquareExponent_log_scale hC hL,a,neg_mul] using hMain

end FixedMass
