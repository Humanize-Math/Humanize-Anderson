import Critical.TransitArcLoopEven
import Critical.TransitArcLoopCancel
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance loopReflectionBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap




namespace Room.LoopReflection


local notation "I" => Grid 4
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData
open Cubic (liftWave gradient drive)
open Outer.Residual

theorem real_tangent (h : s.Room w) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (σ : ℝ) (X : Bloc) (k : I) :
    Cubic.Feed.B ν₀ (h.records σ X j y) (-k) = Cubic.Feed.B ν₀ (h.records σ X j y) k := by
  let v := forward σ w.2.1.2.1 X
  have hs := (ae_restrict_iff' (h.safe_meas hj)).mp (h.tangentJet_eq hw hj v)
  have he := h.records_real hw hj σ X y k
  rw [Cubic.Feed.B,Cubic.Feed.B,← he,Cubic.avg,Cubic.avg,← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [hs] with z hz
  let c := h.contact hj hy
  let F := fun z => h.tangentJet j z v
  let V := arcPotential c.a c.b
  let D := Cubic.tested c.a v.2.1 (h.safe j) F V y z
  change Cubic.marked c.a y (V y z) D (-k) (-k) = conj (Cubic.marked c.a y (V y z) D k k)
  have ha (l) : c.a.ω (-l) = c.a.ω l := even_matrix h.data.G l
  have hv : PreservesReal (V y z) := by
    have hc := c.arc_field z
    rw [show -c.s = y from neg_neg _] at hc
    unfold V
    rw [hc]
    exact real_field h hj hy z
  have hd : unitTorusL2Conjugation (D k) = D (-k) := by
    unfold D Cubic.tested
    by_cases ht : z ∈ h.safe j
    · have hf : PreservesReal (F z) := by
        unfold F
        rw [hz ht]
        exact jet_real h v s.surface j z
      simp only [Set.indicator_of_mem ht]
      exact real_drive ha _ _ hv hf _
    simp [Set.indicator_of_not_mem ht]
  rw [Cubic.marked,Cubic.marked,← inner_unitTorusL2Conjugation,real_lift ha y hv,
    unitTorusL2Conjugation_mode,hd]

end Room.LoopReflection
end Gauge
end Critical.Shield.Method.Vary
