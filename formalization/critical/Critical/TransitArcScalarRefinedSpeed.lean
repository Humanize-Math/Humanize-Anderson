import Critical.TransitArcScalarTiersSpeed
import Critical.TransitArcScalarActualSpeed

noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcRefinedFlowRegularFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance arcRefinedSiteRegularTop : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
variable {K : ℝ} {V : ℝ → Ω → Op} {M : Ω → Op} {E : Set Ω}

variable {U : Ω → Op}

variable {v : State} [IsFiniteMeasure μ]

open Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {Γ : Type} [MeasurableSpace Γ] {r : Action μ Γ} {G₀ T : ℝ}


variable {r₀ : ℝ}

omit [IsFiniteMeasure μ] in
theorem Version.tiers {X Y : Channels Ω} (h : Version μ X Y)
    (hx : Ordered.tiers μ X K G₀ T r₀ t) : Ordered.tiers μ Y K G₀ T r₀ t := by
  refine ⟨hx.plain,hx.marked,?_⟩
  intro α _ _ hp hn p q
  rw [← h.ordered_raw,← h.ordered_linear]
  exact hx.read hp hn p q

omit [IsFiniteMeasure μ] in
theorem Active.refined_speed [IsProbabilityMeasure μ] (h : Active a t U)
    (he : MeasurableSet E) (hi : Integrable M (μ.restrict E))
    (hc : Ordered.tiers μ (readings a U v E M t) K G₀ T r₀ t)
    (hn : Fintype.card ι = 4)
    (hh : 4000000000 ≤ K) (ht : 256 * Stay.traceMass ≤ K)
    (hg : 0 ≤ G₀) (hu : 0 ≤ T)
    (hr : ∀ i j, r.Frequency i j (readings a U v E M t i j).value)
    (p q : ι → I) :
    let Y := readings a U v E M
    let Z := tube (radiusTime t) p q
    let f := fun u => Ordered.raw μ (nodes (Y u) p q)
    let g := fun u => Ordered.linear μ (nodes (Y u) p q)
    DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ g t ∧
    Z * ‖deriv f t‖ ≤ width (radiusTime t) 4 * refined K G₀ (G₀^5) r₀ t ∧
    Z * ‖deriv g t‖ ≤ width (radiusTime t) 4 * refined K G₀ (T*G₀^4) r₀ t := by
  intro Y Z f g
  obtain ⟨_,L,hl,hv,hv'⟩ := h.fixed_version v he hi
  have hf : f = (fun u => Ordered.raw μ (nodes (L u) p q)) :=
    funext fun u => (hv u).ordered_raw _ _
  have hx : g = (fun u => Ordered.linear μ (nodes (L u) p q)) :=
    funext fun u => (hv u).ordered_linear _ _
  rw [hf,hx]
  have hw (i j) : r.Frequency i j (L t i j).value := by rw [← hv']; exact hr i j
  obtain ⟨h₁,h₂⟩ := Ordered.source hl p q
  exact ⟨h₁.diff,h₂.diff,((hv t).tiers hc).speed hn hh ht hg hu hw hl p q⟩

end Critical.Tangent.Cubic
