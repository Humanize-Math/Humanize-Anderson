import FixedMass.PhysicalMeanGeneratorMass
import FixedMass.PhysicalCumulantMassDerivative
import FixedMass.PhysicalArityMassModels

/-! The exact logarithmic mean equation and its covariance-defect bound
for the actual effective ordinary operator. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem physicalMeanMass_hasDerivAt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ α s d M D : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (hα' : α < 1 / 2)
    (hd : 0 < d) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ f, Measurable (fun ω ↦ U ω f))
    (hUnit : ∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1 - U ω * cutoffGreenLog m hm r₀ u))
    (hVb : ∀ u ∈ Metric.ball s d, ∀ ω, ‖ordinaryEffectivePath hm r₀ U u ω‖ ≤ D)
    (hHeat : ∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr₀ u‖ ≤ D) :
    let r (u : ℝ) := Real.exp u*r₀
    let ht := mul_pos hα (cutoffTime_pos hr₀ s)
    let V := ordinaryEffectivePath hm r₀ U
    let a (u : ℝ) := (r u ^ 2 : ℝ) * physicalArityFullMass P ht (V u) 1
    let F := physicalRelativeCumulant P ht (fun _ ↦ V s) (physicalMeanUpwardOrder 0)
    (∀ {J : Type} [Fintype J] a x, physicalHeatCumulant P ht (fun _ : J ↦ V s) ((a+·) ∘ x) =
      physicalHeatCumulant P ht (fun _ : J ↦ V s) x) →
    HasDerivAt a (2*a s + physicalMeanUpwardMass m α (r s) F +
      (2*Real.exp (-(m*(r s)^2)) : ℝ)*(a s)^2) s := by
  intro r ht V a F hS
  have hs : s ∈ Metric.ball s d := Metric.mem_ball_self hd
  have hVm (f : UnitTorusL2) : Measurable (fun ω ↦ V s ω f) :=
    measurable_ordinaryEffectivePath_apply hm hr₀ U hM hU hApply (hUnit s hs) f
  let c (u : ℝ) := physicalArityFullMass P ht (V u) 1
  let G := ∫ x : Fin 1 × Bool → UnitTorus, physicalFrozenCumulantGenerator P hm hr₀ ht U x s
  have hc : HasDerivAt c G s :=
    physicalHeatCumulant_fullMass_hasDerivAt (I := Fin 1) P hm hr₀ ht hd hM hD U hU hApply
      hUnit hVb hHeat
  have hr : HasDerivAt (fun u ↦ ((r u ^ 2 : ℝ) : ℂ)) ((2*(r s)^2 : ℝ) : ℂ) s := by
    have hh := (((Real.hasDerivAt_exp s).mul_const r₀).pow 2).ofReal_comp
    convert hh using 1
    change (↑(2*(Real.exp s*r₀)^2 : ℝ) : ℂ) = ↑((2 : ℝ)*(Real.exp s*r₀)^(2-1)*(Real.exp s*r₀))
    congr 1
    norm_num
    ring
  have hG : (r s ^ 2 : ℝ)*G = physicalMeanUpwardMass m α (r s) F +
      (2*Real.exp (-(m*(r s)^2)) : ℝ)*(a s)^2 := by
    dsimp only [G]
    simp_rw [physicalFrozenCumulantGenerator_eq_sum_generatorSlots]
    exact physicalMeanGenerator_mass_eq (m := m) P hr₀ hα hα' hD s (V s) hVm (hVb s hs) hS
  have hh := hr.mul hc
  convert hh using 1
  change _ = ((2*(r s)^2 : ℝ) : ℂ)*c s + (r s ^ 2 : ℝ)*G
  rw [hG]
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat]
  dsimp only [a,c]
  ring

end FixedMass
