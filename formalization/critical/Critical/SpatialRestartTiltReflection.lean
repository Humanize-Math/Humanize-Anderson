import Critical.SpatialRestartTiltTrace
import Critical.TransitArcLoopEven
import Critical.TransitArcLoopCancel
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance tiltReflectionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem real_slot (h : s.Room w) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (σ : ℝ) (X : Bloc) (k l : I) :
    Cubic.Same ν₀ (h.records σ X j y k l) (h.records σ X j y (-l) (-k)) := by
  let v := forward σ w.2.1.2.1 X
  have hs := (ae_restrict_iff' (h.safe_meas hj)).mp (h.tangentJet_eq hw hj v)
  have he := (ae_restrict_iff' (h.safe_meas hj)).mp (h.tangent_symm hw hj v)
  let c := h.contact hj hy
  let F := fun z => h.tangentJet j z v
  let V := arcPotential c.a c.b
  have ha (l) : c.a.ω (-l) = c.a.ω l := even_matrix h.data.G l
  have hc (z) : V y z = c.field z := by
    have hh := c.arc_field z
    rwa [show -c.s = y from neg_neg _] at hh
  have hv (z) : PreservesReal (V y z) := by
    rw [hc z]
    exact real_field h hj hy z
  constructor
  · refine .of_forall fun z => ?_
    change ⟪e k,V y z (e l)⟫_ℂ = ⟪e (-l), V y z (e (-k))⟫_ℂ
    have hh := inner_unitTorusL2Conjugation (e l) (V y z (e k))
    rw [hv z,unitTorusL2Conjugation_mode,unitTorusL2Conjugation_mode,
      inner_conj_symm,hc z,c.field_symmetric] at hh
    rw [hc z]
    exact hh.symm
  filter_upwards [hs,he] with z hz hz'
  let D := Cubic.tested c.a v.2.1 (h.safe j) F V y z
  change Cubic.marked c.a y (V y z) D k l = Cubic.marked c.a y (V y z) D (-l) (-k)
  have hd : unitTorusL2Conjugation (D k) = D (-k) := by
    unfold D Cubic.tested
    by_cases ht : z ∈ h.safe j
    · have hf : PreservesReal (F z) := by
        unfold F
        rw [hz ht]
        exact jet_real h v s.surface j z
      simp only [Set.indicator_of_mem ht]
      exact real_drive ha _ _ (hv z) hf _
    simp [Set.indicator_of_not_mem ht]
  have h₀ : Cubic.marked c.a y (V y z) D (-l) (-k) = conj (Cubic.marked c.a y (V y z) D l k) := by
    rw [Cubic.marked,Cubic.marked,← inner_unitTorusL2Conjugation,real_lift ha y (hv z),
      unitTorusL2Conjugation_mode,hd]
  rw [h₀]
  symm
  unfold Cubic.marked D Cubic.tested F
  by_cases ht : z ∈ h.safe j
  · simp only [Set.indicator_of_mem ht]
    rw [inner_conj_symm,Cubic.drive,Cubic.drive,inner_neg_right,inner_neg_left,
      inner_add_left,inner_add_right,hz' ht,Cubic.gradient_symmetric]
  simp [Set.indicator_of_not_mem ht]

end Room.LoopReflection
end Gauge
end Critical.Shield.Method.Vary
