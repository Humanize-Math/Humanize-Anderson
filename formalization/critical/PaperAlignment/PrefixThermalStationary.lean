import PaperAlignment.PrefixThermalTensor
import Critical.MeanStationary

/-! Stationary relative coordinates and symmetry of the mean kernel at the chosen width. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance thinStationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance thinStationProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 850000

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {Z : Type} [MeasurableSpace Z] {V D : Z → UnitTorusOperator}
    {a : RealAxis.HeatSymbol} {μ : Measure Z} [IsProbabilityMeasure μ] {x : ℝ}

namespace Mean

def core_σ (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) (z : Pair) :=
  ∫ u, physicalHeatSmoothedKernel (short_time x) (V u) z ∂μ

def first_σ (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) :=
  physicalRelativeCumulant μ (short_time x) (fun _ : Fin 1 => V) physicalMeanEndpointOrder

def second_σ (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) :=
  physicalRelativeCumulant μ (short_time x) (fun _ : Fin 2 => V) coarseCovarianceOrder

omit [IsProbabilityMeasure μ] in
theorem core_eq_σ (z : Pair) : core_σ μ V x z = tensor_σ μ V x (ends z) := by
  rw [tensor_σ,physicalHeatCumulant,uvOrderedCumulant_fin_one]
  rfl

omit [IsProbabilityMeasure μ] in
theorem origin_σ (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) :
    first_σ μ V x = meanRelativeKernel (core_σ μ V x) :=
  funext (physicalRelativeCumulant_mean_eq_expectedHeatKernel μ (short_time x) V)

theorem core_cont_σ (h : Inputs V D a x) (μ : Measure Z) [IsProbabilityMeasure μ] :
    Continuous (core_σ μ V x) := by
  have he : Continuous ends := by
    apply continuous_pi
    rintro ⟨i,b⟩
    cases b
    · exact continuous_fst
    · exact continuous_snd
  exact (show core_σ μ V x = tensor_σ μ V x ∘ ends from funext fun _ => core_eq_σ _).symm ▸
    (h.tensor_cont_σ μ).comp he

omit [IsProbabilityMeasure μ] in
theorem station_σ (h : Stationary_σ μ V x) {J : Type} [Fintype J] (t : UnitTorus) (z : Ends J) :
    physicalHeatCumulant μ (short_time x) (fun _ : J => V) ((t+·) ∘ z) =
      physicalHeatCumulant μ (short_time x) (fun _ : J => V) z := by
  let e := (Fintype.equivFin J).symm
  rw [← physicalHeatCumulant_slot_reindex μ (short_time x) V e,
      ← physicalHeatCumulant_slot_reindex μ (short_time x) V e z]
  simp only [Function.comp_def,add_comm t]
  exact h _ t (z ∘ Equiv.prodCongr e (Equiv.refl Bool))

omit [IsProbabilityMeasure μ] in
theorem core_shift_σ (h : Stationary_σ μ V x) (t : UnitTorus) (z : Pair) :
    core_σ μ V x (t+z.1,t+z.2) = core_σ μ V x z := by
  rw [core_eq_σ,core_eq_σ]
  have he : ends (t+z.1,t+z.2) = (t+·) ∘ ends z := by
    funext j
    simp only [ends,comp_apply,apply_ite (t+·)]
  rw [he]
  exact station_σ h t _

omit [IsProbabilityMeasure μ] in
theorem even_σ (hs : Stationary_σ μ V x) (hr : Preserves V) (hv : Symmetric V)
    (y : Fin 1 → UnitTorus) : first_σ μ V x (-y) = first_σ μ V x y := by
  have ht := core_shift_σ hs (y 0) (0,-y 0)
  rw [add_zero,add_neg_cancel] at ht
  rw [origin_σ]
  change core_σ μ V x (0,-y 0) = core_σ μ V x (0,y 0)
  rw [← ht]
  apply integral_congr_ae
  filter_upwards with z
  rw [← physicalHeatSmoothedKernel_real_of_conjugation (short_time x) _ (hr z) (y 0) 0,
    ← physicalHeatSmoothedKernel_real_of_conjugation (short_time x) _ (hr z) 0 (y 0)]
  unfold physicalHeatSmoothedKernel
  rw [← hv z,← inner_conj_symm,Complex.conj_re]

end Mean
end Critical.Shield.Alarm.Mass.Force
