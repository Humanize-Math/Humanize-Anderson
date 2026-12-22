import PaperAlignment.AmplitudePivot

/-! Restrict the measured trial, while taking the terminal direction
in the original full body of the physical board. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance amplitudeShotFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Critical.Amplitude (axisRead scalarLine threeRows LastAxis)
namespace Shooting
variable (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < g) (hq : g^2*N ≤ 64)

variable (he : |d| ≤ C)
  (hf : Matched (T.m 0) (T.b 0) C d N g a b)
  (hi : T.Initial ((h.geometry p hg hq).budget h.ready) (h.geometry p hg hq).size a b)
  (ht : T.Iteration ((h.geometry p hg hq).budget h.ready) (h.geometry p hg hq).size a b)

include he hf hi ht in
theorem axis_decay (haxis : LastAxis (resolved h p hg hq he hf hi ht).t) :
    ∃ (u : ℝ) (v : State), v.2.2 = (-u) • scalarLine ∧
      Decays N A θ C g d (axisRows T) v := by
  let z := resolved h p hg hq he hf hi ht
  obtain ⟨x,⟨hx,h₀,hv,hm,hD⟩,_⟩ := axis_shot z haxis
  let ρ := Amplitude.insert x
  have he' : (axisRows T).matrix (Tangent.Radii.count N A θ)
      (Tangent.Match.trial a b g (1,ρ)) = 0 := axis_matrix hx
  have hline : (z.move ρ).2.2 = (-x.2.2) • scalarLine := (neg_smul _ _).symm
  refine ⟨x.2.2,z.move ρ,hline,a,b,ρ,hf,resolved_same h p hg hq he hf hi ht ρ,he',?_⟩
  have hu : Trajectory.physicalSpeed g (z.move ρ) = z.forward ρ := (z.signs ρ).symm
  rw [hu]
  refine ⟨?_,hv,hm,hD⟩
  let s := Tangent.Radii.radius N A θ 0
  have hs : 0 < s^2 := sq_pos_of_pos (p.pos (Nat.zero_le _))
  change |a / s^2 + ρ.1 / s^2| * s^2 ≤ 2*N
  rw [← add_div,abs_div,abs_of_pos hs,div_mul_cancel₀ _ hs.ne']
  exact (abs_add_le a ρ.1).trans (by linarith only [hf.small,h₀,h.ready.large])

#print axioms axis_decay
end Shooting
end Critical.Shield.Method.Vary
