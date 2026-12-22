import Critical.TangentFlowDrive
import Critical.TangentFlowLedger


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowSiteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance ovNextSiteSiteTop : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
variable {K : ℝ} {V : ℝ → Ω → Op} {M : Ω → Op} {E : Set Ω}

def tested (a : RealAxis.HeatSymbol) (v : State) (E : Set Ω) (M : Ω → Op)
    (V : ℝ → Ω → Op) (t : ℝ) (z : Ω) (i : I) :=
  E.indicator (fun x => drive a v (M x) t (V t x) i) z

structure Ordinary (a : RealAxis.HeatSymbol) (t K : ℝ) (V : ℝ → Ω → Op) : Prop where
  positive : 0 ≤ K
  equation : ∀ z, ordinaryEq a t (fun s => V s z)
  symmetric : ∀ z u w, ⟪V t z u,w⟫_ℂ = ⟪u,V t z w⟫_ℂ
  column : ∀ j, Measurable (fun z => V t z (e j))
  cost : ∀ z, ‖V t z‖ ≤ K
  lift : ∀ z, ‖liftWave a t (V t z)‖ ≤ K

variable (v : State)

theorem Ordinary.frame (h : Ordinary a t K V) (he : MeasurableSet E)
    (hm : StronglyMeasurable M) :
    Frame a t K V (tested a v E M V) (tested a v E (fun z => (M z).adjoint) V) := by
  refine ⟨h.positive,?_,h.column,?_,h.cost,h.lift⟩
  · intro z
    classical
    by_cases hz : z ∈ E
    · have h₁ (S : Ω → Op) (u : ℝ) : tested a v E S V u z = drive a v (S z) u (V u z) := by
        funext i
        exact Set.indicator_of_mem hz _
      simpa only [h₁] using
        (h.equation z).driven v (M z) (h.symmetric z)
    refine ⟨h.equation z,h.symmetric z,?_,?_⟩
    · intro j
      simp only [tested,Set.indicator_of_not_mem hz]
      exact continuousAt_const
    intro i j
    simp [tested,hz]
  · intro j
    have hg : Measurable (fun z => gradient a v t (V t z) j) :=
      measurable_const.add ((fraction a v).measurable.comp
        ((h.column j).sub ((heat a _).measurable.comp (h.column j))))
    have hw : Measurable (fun z => liftWave a t (V t z) (e j)) :=
      measurable_const.add ((green a (radiusTime t)).measurable.comp (h.column j))
    have hp : Continuous (fun p : Op × H => p.1 p.2) := continuous_fst.clm_apply continuous_snd
    exact (hg.add (hp.comp_stronglyMeasurable (hm.prodMk hw.stronglyMeasurable)).measurable).neg.indicator he

theorem Ordinary.costs (h : Ordinary a t K V) (z : Ω) (E : Set Ω) (M : Ω → Op) (j : I) :
    ‖tested a v E M V t z j‖ ≤ loadRate v K j*(1+‖M z‖) := by
  have hh := h.positive
  by_cases hz : z ∈ E
  · rw [tested,Set.indicator_of_mem hz]
    exact drive_bound v _ _ _ _ _ hh (h.cost z) (h.lift z)
      (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left zero_le_one)
  rw [tested,Set.indicator_of_not_mem hz,norm_zero]
  unfold loadRate
  positivity

theorem Ordinary.test [IsFiniteMeasure μ] (h : ∀ᶠ u in 𝓝 t, Ordinary a u K V)
    (he : MeasurableSet E) (hm : StronglyMeasurable M) (hi : Integrable M μ) :
    Equation μ a t (fun z => 1+‖M z‖) (ledger a V (tested a v E M V)) := by
  refine frame_equation (fun z => by positivity) ((integrable_const _).add hi.norm)
    (h.mono fun _ hu => hu.frame v he hm) ?_
  intro i
  have hh := h.self_of_nhds.positive
  refine ⟨loadRate v K i,by unfold loadRate; positivity,?_⟩
  filter_upwards [h] with u hu z
  exact ⟨Ordinary.costs v hu z E M i,by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using
      Ordinary.costs v hu z E (fun y => (M y).adjoint) i⟩


end Critical.Tangent.Cubic
