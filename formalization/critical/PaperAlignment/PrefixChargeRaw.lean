import Critical.PairPrefixSeed
import FixedMass.PhysicalPureNoiseCovarianceMass

/-! Exact integral of the microscopic Gaussian pair on the base white
noise space. No spectral gap or clipping hypothesis enters this mass. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Scan
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance paperRawChargeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 860000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {n : ℕ}

open Force

open private memLp_prod_of_uniform_sections from FixedMass.PhysicalMixedCumulantIntegrability

theorem raw_pair_mass (i : Cutoff) {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hu : α*r^2 ≤ 1) :
    let ht := mul_pos hα (sq_pos_of_pos hr)
    Integrable (rawPair W φ i ht) ∧ (∫ z, rawPair W φ i ht z) =
      (coupling i.strength i.ε : ℂ)^2 := by
  intro ht
  let g := coupling i.strength i.ε
  let V (_ : Fin 2) (ω : Ω) := torusMultiplication ((g : ℂ) • φ.sample W i.ε ω)
  have he : rawPair W φ i ht = physicalHeatCumulant (P : Measure Ω) ht V :=
    funext (rawPair_eq W φ i ht)
  rw [he]
  have hV (j : Fin 2) (f : UnitTorusL2) : Measurable (fun ω => V j ω f) := by
    exact (torusMultiplicationCLM.continuous.measurable.comp
      ((φ.measurable_sample W i.ε).const_smul (g : ℂ))).apply_continuousLinearMap f
  obtain ⟨A,_,ha⟩ := raw_bound φ hα 2
  have hSlot : ∀ j, MemLp (fun z : (UnitTorus × UnitTorus) × Ω ↦
      physicalHeatSmoothedKernel ht (V j z.2) z.1)
      2 (((volume : Measure UnitTorus).prod volume).prod (P : Measure Ω)) := by
    intro j
    have hh := measurable_physicalHeatKernelField ht (V j) (hV j)
    have hsec (z : UnitTorus × UnitTorus) :
        eLpNorm (fun ω => physicalHeatSmoothedKernel ht (V j ω) z) (↑(2:ℕ)) (P : Measure Ω) ≤
          ENNReal.ofReal (A*r⁻¹^6*coupling i.strength i.ε) := by
      have hh := ha W i hr hu z
      rw [resampled_norm W φ i (raw_meas i _ _)] at hh
      simp only [Function.comp_def,rawEntry,φ.rawPotential_sample_eq_smul] at hh
      exact hh
    simpa only [Nat.cast_ofNat] using memLp_prod_of_uniform_sections
      (ν := (volume : Measure UnitTorus).prod volume) (by decide : 0 < 2) _ hh hsec
  refine ⟨physicalHeatCumulant_two_integrable_of_memLp ht V hSlot,?_⟩
  rw [integral_physicalHeatCumulant_two_eq_constant _ ht V
    (physicalHeatCumulant_two_block_integrable_of_memLp ht V hSlot)]
  let u := torusOperatorMode 1 (0 : Grid 4)
  let X (ω : Ω) : ℂ := (g*W.evaluate (torusConstantNoiseTest 1) ω : ℝ)
  have hAE (j : Fin 2) : (fun ω => ⟪u,V j ω u⟫_ℂ) =ᵐ[(P : Measure Ω)] X :=
    ae_constantMode_microscopicNoise_eq_whiteNoise φ W i.positive g
  rw [uvOrderedCumulant_congr_ae _ _ hAE,uvOrderedCumulant_two]
  have hMean : (∫ ω, X ω ∂(P : Measure Ω)) = 0 := by
    simp only [X,integral_complex_ofReal,integral_const_mul,
      whiteNoise_terminalMean_eq_zero W,mul_zero,Complex.ofReal_zero]
  have hVar : (∫ ω, W.evaluate (torusConstantNoiseTest 1) ω *
      W.evaluate (torusConstantNoiseTest 1) ω ∂(P : Measure Ω)) = 1 := by
    rw [W.integral_noise_product]
    exact torusConstantNoiseTest_inner_self
  rw [hMean,mul_zero,sub_zero]
  have hX (ω : Ω) : X ω * X ω = (((g^2)*(W.evaluate (torusConstantNoiseTest 1) ω *
      W.evaluate (torusConstantNoiseTest 1) ω) : ℝ) : ℂ) := by
    dsimp only [X]
    push_cast
    ring
  simp_rw [hX]
  rw [integral_complex_ofReal,integral_const_mul,hVar,mul_one,Complex.ofReal_pow]

end Critical.Shield.Alarm.OffBall.Source.Boot
