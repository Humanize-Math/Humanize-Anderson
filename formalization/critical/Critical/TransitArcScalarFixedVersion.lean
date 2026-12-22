import Critical.TangentFlowRegular
import Critical.TransitArcScalarMovement


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcSixFlowRegularFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance arcSixSiteRegularTop : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
variable {K : ℝ} {V : ℝ → Ω → Op} {M : Ω → Op} {E : Set Ω}

variable {U : Ω → Op}

variable {v : State} [IsFiniteMeasure μ]

theorem Active.fixed_version (h : Active a t U) (v : State)
    (he : MeasurableSet E) (hi : Integrable M (μ.restrict E)) :
    ∃ (Y : Ω → ℝ) (W : ℝ → Channels Ω), Equation μ a t Y W ∧
      (∀ s, Version μ (readings a U v E M s) (W s)) ∧
      ∀ s i j, (readings a U v E M s i j).value = (W s i j).value := by
  have hh := (integrable_indicator_iff he).mpr hi
  let T := hh.aestronglyMeasurable.mk (E.indicator M)
  have hc : StronglyMeasurable T := hh.aestronglyMeasurable.stronglyMeasurable_mk
  have hd : E.indicator M =ᵐ[μ] T := hh.aestronglyMeasurable.ae_eq_mk
  obtain ⟨K,hK⟩ := h.regular
  refine ⟨_,_,Ordinary.test v hK he hc (hh.congr hd),?_,fun _ _ _ => rfl⟩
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

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : Channels Ω}

omit [IsFiniteMeasure μ] [DecidableEq ι] in
theorem Version.ordered_raw (h : Version μ X Y) (p q : ι → I) :
    Ordered.raw μ (Ordered.nodes X p q) = Ordered.raw μ (Ordered.nodes Y p q) :=
  uvOrderedCumulant_congr_ae _ _ (fun i => (h (p i) (q i)).left)

omit [IsFiniteMeasure μ] in
theorem Version.ordered_linear (h : Version μ X Y) (p q : ι → I) :
    Ordered.linear μ (Ordered.nodes X p q) = Ordered.linear μ (Ordered.nodes Y p q) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold Ordered.markedAt
  apply uvOrderedCumulant_congr_ae
  intro j
  by_cases hj : j = i
  · rw [if_pos hj,if_pos hj]
    exact (h (p j) (q j)).right
  rw [if_neg hj,if_neg hj]
  exact (h (p j) (q j)).left

omit [IsFiniteMeasure μ] in
theorem Version.crude {s K g T : ℝ} (h : Version μ X Y)
    (hx : Ordered.crude μ X s K g T) : Ordered.crude μ Y s K g T := by
  refine ⟨hx.plain,hx.marked,?_⟩
  intro α _ _ hp hn p q
  rw [← h.ordered_raw,← h.ordered_linear]
  exact hx.read hp hn p q

end Critical.Tangent.Cubic
