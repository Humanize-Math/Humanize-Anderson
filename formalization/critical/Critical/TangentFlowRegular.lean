import Critical.TangentFlowAgreement
import Critical.TangentFlowCut


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowRegularFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Shield.Alarm.Mass (green heat connector deriv_green heat_repr multiplier_sum)
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1

open Shield.Method.Vary (kineticJet kineticJet_repr)
open Shield.Alarm.Mass (green_repr norm_heat heat_cont radius_deriv)
open Trajectory.Body (G kinetic cube)
local notation "State" => Trajectory.Body

attribute [local instance] Critical.fourier_separable
local instance ovNextSiteRegularTop : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
variable {K : ℝ} {V : ℝ → Ω → Op} {M : Ω → Op} {E : Set Ω}

variable {U : Ω → Op}

def readings (a : RealAxis.HeatSymbol) (U : Ω → Op) (v : State) (E : Set Ω)
    (M : Ω → Op) := ledger a (analytic a U) (tested a v E M (analytic a U))

variable {v : State} [IsFiniteMeasure μ]

theorem Active.representative (h : Active a t U) (v : State)
    (he : MeasurableSet E) (hi : Integrable M (μ.restrict E)) :
    ∃ (Y : Ω → ℝ) (W : ℝ → Channels Ω), Equation μ a t Y W ∧
      ∀ s, Version μ (readings a U v E M s) (W s) := by
  have hh := (integrable_indicator_iff he).mpr hi
  let T := hh.aestronglyMeasurable.mk (E.indicator M)
  have hc : StronglyMeasurable T := hh.aestronglyMeasurable.stronglyMeasurable_mk
  have hd : E.indicator M =ᵐ[μ] T := hh.aestronglyMeasurable.ae_eq_mk
  obtain ⟨K,hK⟩ := h.regular
  refine ⟨_,_,Ordinary.test v hK he hc (hh.congr hd),?_⟩
  intro s i j
  refine ⟨.rfl,?_⟩
  filter_upwards [hd] with z hz
  change marked a s (analytic a U s z) (tested a v E M (analytic a U) s z) i j =
    marked a s (analytic a U s z) (tested a v E T (analytic a U) s z) i j
  unfold marked tested
  by_cases h₁ : z ∈ E
  · rw [Set.indicator_of_mem h₁] at hz
    rw [Set.indicator_of_mem h₁,Set.indicator_of_mem h₁,hz]
  rw [Set.indicator_of_not_mem h₁,Set.indicator_of_not_mem h₁]

theorem arc_smooth {s D g R C : ℝ} (hst : s ≤ t)
    (he : MeasurableSet E) (hi : Integrable M (μ.restrict E))
    (h : ∀ u ∈ Set.Icc s t, Active a u U)
    (hc : ∀ u ∈ Set.Icc s t, PieceAt μ D g R C u (readings a U v E M u)) :
    Smooth μ a (readings a U v E M) D g R C s t := by
  refine ⟨hst,hc,?_,?_⟩
  · intro k u hu
    obtain ⟨Y,W,hW,hw⟩ := (h u hu).representative v he hi
    rw [(hw u).split k]
    exact (hW.cubic k).congr_of_eventuallyEq (.of_forall fun x => (hw x).cubic k)
  intro u hu
  obtain ⟨Y,W,hW,hw⟩ := (h u hu).representative v he hi
  rw [(hw u).link]
  exact hW.covariance.congr_of_eventuallyEq (.of_forall fun x => (hw x).cov)


end Critical.Tangent.Cubic
