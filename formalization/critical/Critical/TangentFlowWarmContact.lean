import Critical.TangentFlowWarmProbe
import Critical.TangentFlowWarmRead
import Critical.PivotIntegrable

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance thirdWarmContactInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
local notation "State" => Trajectory.Body
variable {Q : KineticMatrix}


open Cubic (Channels readings)
open Cubic.Warm


open scoped ENNReal

def probeRead (hu : a.S ≤ 1) (E : Set Z) (M : Z → Op) (v : State) (L : Tap) :
    Cubic.Slot Z :=
  ⟨fun z => L (Cubic.Warm.smoothing (show 0 < a.S/32 by have := a.positive; positivity) (a.field z)),
   E.indicator (fun z => L (Cubic.Warm.smoothing (show 0 < a.S/2/32 by have := a.positive; positivity)
     (Cubic.Warm.adapted a.a a.positive hu a.base (sandwich a z v (M z)))))⟩

theorem probeRead_apply (hu : a.S ≤ 1) (E : Set Z) (M : Z → Op) (v : State) (i j : I) :
    probeRead a hu E M v (tap i j) = heatedSlots a hu E M v i j := rfl

theorem field_top {μ : Measure Z} (hV : StronglyMeasurable a.b.V)
    (hc : 0 ≤ C) (h : ∀ z, ‖a.b.V z‖ ≤ C) : MemLp a.field ∞ μ := by
  have ht := a.positive
  have hp := a.pos
  exact memLp_top_of_bound (hV.neg.add ((hV.mul (green_meas a hV)).mul hV)).aestronglyMeasurable
    (C+C*(a.S/δ)*C) (.of_forall fun z =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun u => a.field_bound hc h u z))

theorem probeRead_line {μ : Measure Z} [IsFiniteMeasure μ] {M : Z → Op} {E : Set Z}
    (hu : a.S ≤ 1) (hV : StronglyMeasurable a.b.V)
    (hc : 0 ≤ C) (h : ∀ z, ‖a.b.V z‖ ≤ C)
    (he : MeasurableSet E) (hi : Integrable M (μ.restrict E)) (v : State) :
    Cubic.Warm.Line μ (probeRead a hu E M v) := by
  have ht := a.positive
  have hs : 0 < a.S/32 := by positivity
  have hr : 0 < a.S/2/32 := by positivity
  have hb : a.base^2 ≤ a.S^2 := by
    apply pow_le_pow_left₀ a.base_pos.le
    rw [a.base_eq]
    linarith only [Real.add_one_le_exp (-a.S)]
  have hw := finite_sandwich a hV h hi v
  let W z := Cubic.Warm.adapted a.a a.positive hu a.base (sandwich a z v (M z))
  have hW : Integrable W (μ.restrict E) := by
    have hm : Continuous (Cubic.Warm.adapted a.a a.positive hu a.base) := by
      unfold Cubic.Warm.adapted
      fun_prop
    exact (hw.norm.const_mul (128^2)).mono' (hm.comp_aestronglyMeasurable hw.1)
      (.of_forall fun z => adapted_norm a.a ht hu hb _)
  have hw' := (Cubic.Warm.smoothing hr).comp_memLp'
    (memLp_one_iff_integrable.mpr ((integrable_indicator_iff he).mpr hW))
  refine ⟨⟨_,(Cubic.Warm.smoothing hs).comp_memLp' (field_top a (μ:=μ) hV hc h),fun _ _ => rfl⟩,
    ⟨_,hw',fun L z => ?_⟩⟩
  change E.indicator (fun z => L (Cubic.Warm.smoothing hr (W z))) z =
    L (Cubic.Warm.smoothing hr (E.indicator W z))
  by_cases hz : z ∈ E
  · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz]
  rw [Set.indicator_of_not_mem hz,Set.indicator_of_not_mem hz,map_zero,map_zero]

end Critical.Shield.Method.Vary.Gauge.Shot
