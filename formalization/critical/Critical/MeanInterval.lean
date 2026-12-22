import Critical.MeanTransport
import Critical.MeanDuhamel

/-! On one interval with fixed screening data, evaluate the mean at
a common future time and charge its projected generator only once. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 240000

namespace Mean
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : ℝ → Z → UnitTorusOperator} {a b t y : ℝ}

theorem generator_one (μ : Measure Z) (V D : Z → UnitTorusOperator) (y : ℝ) :
    generator μ V D y ∘ Segment.site physicalMeanEndpointOrder = first μ D y := by
  have he : vary V D (0 : Fin 1) = fun _ => D := by
    funext j
    simp only [vary,Subsingleton.elim j (0 : Fin 1),if_true]
  funext z
  rw [comp_apply,generator,Fin.sum_univ_one,he]
  rfl

theorem interval_raw (h : Segment V D a b) (μ : Measure Z) [IsProbabilityMeasure μ]
    (ht : t ∈ Icc a b) (y : ℝ) :
    IntegrableOn (fun s => price μ (D s) y) (Ioc a t) ∧
      price μ (V t) y ≤ price μ (V a) y + ∫ s in Ioc a t, price μ (D s) y := by
  have hh := h.projected μ ht y physicalMeanEndpointOrder (4-2*(1:ℤ))
  dsimp only at hh
  simp only [generator_one] at hh
  exact hh

structure Regular (μ : Measure Z) (V D : Z → UnitTorusOperator)
    (κ : RealAxis.HeatSymbol) (x : ℝ) : Prop where
  input : Inputs V D κ x
  real : Preserves V
  field : Stationary μ V x
  tangent : Stationary μ D x

theorem interval :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {V D : ℝ → Z → UnitTorusOperator} {a b t y : ℝ} {κ : RealAxis.HeatSymbol}
      {G : KineticMatrix} (hG : matrixCube G (1/8)), κ = matrixHeat G hG →
      Segment V D a b → t ∈ Icc a b → t ≤ y → Real.exp y ≤ 1 → 2*Real.pi*Real.exp y ≤ 1 →
      (∀ s ∈ Ioo a t, Regular μ (V s) (D s) κ s) →
      ∀ F : ℝ → ℝ, IntegrableOn F (Ioc a t) →
      (∀ s ∈ Ioo a t, due μ (V s) s y ≤ F s) →
      price μ (V t) y ≤ price μ (V a) y + C*∫ s in Ioc a t, F s := by
  obtain ⟨C,hC,h⟩ := transport
  refine ⟨C,hC,?_⟩
  intro Z _ μ _ V D a b t y κ G hG he hv ht hy hr hπ hu F hF hd
  obtain ⟨hi,hb⟩ := interval_raw hv μ ht y
  refine hb.trans (add_le_add_left ?_ _)
  rw [← integral_const_mul]
  refine integral_mono_ae hi (hF.const_mul C) ?_
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
  have hl := hs.2.trans_le hy
  have ht' := (Real.exp_lt_exp.mpr hl).le
  obtain ⟨hin,hre,hst,hdt⟩ := hu s hs
  exact (h hG he hl (ht'.trans hr)
    ((mul_le_mul_of_nonneg_left ht' (by positivity)).trans hπ)
    hin hre hst hdt (hv.change.limit s 1)).trans
      (mul_le_mul_of_nonneg_left (hd s hs) hC)

end Mean
end Critical.Shield.Alarm.Mass.Force
