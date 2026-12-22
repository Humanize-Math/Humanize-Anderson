import Critical.MeanConnector
import Critical.MeanUpward
import Critical.AlarmScaleRates

/-! The two-point mean is even for a real symmetric stationary
operator. This applies also to the velocity, at each fixed time. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 670000

variable {Z : Type} [MeasurableSpace Z] {V D : Z → UnitTorusOperator}
    {a : RealAxis.HeatSymbol} {μ : Measure Z} [IsProbabilityMeasure μ] {x : ℝ}

namespace Mean

def core (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) (z : Pair) :=
  ∫ u, physicalHeatSmoothedKernel (peeling x) (V u) z ∂μ

def first (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) :=
  physicalRelativeCumulant μ (peeling x) (fun _ : Fin 1 => V) physicalMeanEndpointOrder

def second (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) :=
  physicalRelativeCumulant μ (peeling x) (fun _ : Fin 2 => V) coarseCovarianceOrder

def ends (z : Pair) (j : Fin 1 × Bool) := if j.2 then z.2 else z.1

omit [IsProbabilityMeasure μ] in
theorem core_eq (z : Pair) : core μ V x z = tensor μ V x (ends z) := by
  rw [tensor,physicalHeatCumulant,uvOrderedCumulant_fin_one]
  rfl

omit [IsProbabilityMeasure μ] in
theorem origin (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) :
    first μ V x = meanRelativeKernel (core μ V x) :=
  funext (physicalRelativeCumulant_mean_eq_expectedHeatKernel μ (peeling x) V)

theorem core_cont (h : Inputs V D a x) (μ : Measure Z) [IsProbabilityMeasure μ] :
    Continuous (core μ V x) := by
  have he : Continuous ends := by
    apply continuous_pi
    rintro ⟨i,b⟩
    cases b
    · exact continuous_fst
    · exact continuous_snd
  exact (show core μ V x = tensor μ V x ∘ ends from funext fun _ => core_eq _).symm ▸
    (h.tensor_cont μ).comp he

omit [IsProbabilityMeasure μ] in
theorem station (h : Stationary μ V x) {J : Type} [Fintype J] (t : UnitTorus) (z : Ends J) :
    physicalHeatCumulant μ (peeling x) (fun _ : J => V) ((t+·) ∘ z) =
      physicalHeatCumulant μ (peeling x) (fun _ : J => V) z := by
  let e := (Fintype.equivFin J).symm
  rw [← physicalHeatCumulant_slot_reindex μ (peeling x) V e,
      ← physicalHeatCumulant_slot_reindex μ (peeling x) V e z]
  simp only [Function.comp_def,add_comm t]
  exact h _ t (z ∘ Equiv.prodCongr e (Equiv.refl Bool))

omit [IsProbabilityMeasure μ] in
theorem core_shift (h : Stationary μ V x) (t : UnitTorus) (z : Pair) :
    core μ V x (t+z.1,t+z.2) = core μ V x z := by
  rw [core_eq,core_eq]
  have he : ends (t+z.1,t+z.2) = (t+·) ∘ ends z := by
    funext j
    simp only [ends,comp_apply,apply_ite (t+·)]
  rw [he]
  exact station h t _

def Preserves (V : Z → UnitTorusOperator) :=
  ∀ z f, unitTorusL2Conjugation (V z f) = V z (unitTorusL2Conjugation f)

def Symmetric (V : Z → UnitTorusOperator) :=
  ∀ z f g, ⟪V z f,g⟫_ℂ = ⟪f,V z g⟫_ℂ

theorem velocity_symm (h : Inputs V D a x) : Symmetric D := by
  intro z f g
  simp only [h.split,ContinuousLinearMap.mul_apply,h.symm,connector_symm]

theorem velocity_real (h : Inputs V D a x) {G : KineticMatrix}
    (hG : matrixCube G (1/8)) (ha : a = matrixHeat G hG) (hr : Preserves V) : Preserves D := by
  intro z f
  simp only [h.split,ha,ContinuousLinearMap.mul_apply,hr z,connector_real]

omit [IsProbabilityMeasure μ] in
theorem even (hs : Stationary μ V x) (hr : Preserves V) (hv : Symmetric V)
    (y : Fin 1 → UnitTorus) : first μ V x (-y) = first μ V x y := by
  have ht := core_shift hs (y 0) (0,-y 0)
  rw [add_zero,add_neg_cancel] at ht
  rw [origin]
  change core μ V x (0,-y 0) = core μ V x (0,y 0)
  rw [← ht]
  apply integral_congr_ae
  filter_upwards with z
  rw [← physicalHeatSmoothedKernel_real_of_conjugation (peeling x) _ (hr z) (y 0) 0,
    ← physicalHeatSmoothedKernel_real_of_conjugation (peeling x) _ (hr z) 0 (y 0)]
  unfold physicalHeatSmoothedKernel
  rw [← hv z,← inner_conj_symm,Complex.conj_re]

end Mean
end Critical.Shield.Alarm.Mass.Force
