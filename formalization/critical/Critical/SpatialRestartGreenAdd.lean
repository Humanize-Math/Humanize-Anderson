import Critical.SpatialRestartGreenRare
import Critical.AnnulusEvenCore
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance greenAddFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}

open Tangent.Even
variable {μ : Measure Y} {V : Y → Op}
variable {B : ℝ} (q : Scheme β B)

theorem split_bill {S : Set Y} {f : Y → ℂ}
    (hs : MeasurableSet S) (hg : Bound (μ.restrict Sᶜ) 128 f D)
    (hb : Bound (μ.restrict S) 128 f L) : Bound μ 128 f (D+L) := by
  refine Bound_congr ((hg.indicator hs.compl).add (hb.indicator hs) (by decide)) ?_
  exact Eventually.of_forall fun x => by by_cases hx : x ∈ S <;> simp [hx]

theorem blended [IsFiniteMeasure μ] {G : KineticMatrix} (hG : matrixCube G (1/8))
    (ha : a.a = matrixHeat G hG) (he : a.b.ref.D = b.b.ref.D)
    (h : a.a = b.a) (hs : Alarm.Thermal.Slender (-a.s)) (hl : 4*b.S ≤ a.S)
    (hz : ∀ z, Decay.Prepared (a.b.V z) (Real.exp (-a.s)) B)
    (p : PT) {P E F T Z : ℝ} (hP : 0 ≤ P) (hE : E ≤ 1) (hE₀ : 0 ≤ E)
    (hm : AEStronglyMeasurable V μ)
    (hme : AEStronglyMeasurable (fun z => Reading.drift a b z (V z) p) μ)
    (hT : Bound μ 128 (fun z => b.S*‖V z‖) T)
    (hf : ∀ u : PT, Bound μ 128 (fun z => Reading.report b.positive (V z) u) F)
    {S : Set Y} (hS : MeasurableSet S)
    (hq : ∀ᵐ z ∂μ.restrict Sᶜ, ∀ x ∈ ({p.1,p.2} : Set UnitTorus),
      Small a b z x (Real.exp (-a.s)) q.κ q.L P E)
    (hr : ∀ u : PT, Bound (μ.restrict S) 128 (fun z => Reading.report b.positive (V z) u) Z)
    (hi : Bound (μ.restrict S) 128 (fun z => image a b z (V z) p) Z) :
    Bound μ 128 (fun z => Reading.drift a b z (V z) p)
      (bill q (a.S/b.S) P E F T + rareBill q (a.S/b.S) Z) :=
  split_bill hS
    (drift_on q hG ha he h hs hl hz p hP hE hE₀
      (hm.mono_measure Measure.restrict_le_self) (hme.mono_measure Measure.restrict_le_self)
      (hT.mono_measure Measure.restrict_le_self)
      (fun u => (hf u).mono_measure Measure.restrict_le_self) hq)
    (drift_rare q hG ha h hs hl hz p (hm.mono_measure Measure.restrict_le_self)
      (hme.mono_measure Measure.restrict_le_self) hr hi)

end Critical.Shield.Method.Vary.Gauge.Board.Green
