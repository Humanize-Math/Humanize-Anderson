import PaperAlignment.PowerCrudeFreeCodec
import Critical.AnnulusFrozenProducts
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcLensPrefixBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 120000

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


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
open Alarm.OffBall Tangent.Even
set_option Elab.async false

/-- Keep the levels 0 through l and resample only the strictly later ones. -/
def prefixJoin (l : ℕ) (u : (ℕ → Ω) × (ℕ → Ω)) (i : ℕ) :=
  if i ≤ l then u.1 i else u.2 i

variable (P) in
theorem prefixJoin_law (l : ℕ) :
    MeasurePreserving (prefixJoin (Ω := Ω) l) ((ν₀).prod ν₀) ν₀ := by
  let Q (i : ℕ) := if i ≤ l then (Prod.fst : Ω × Ω → Ω) else Prod.snd
  have hh (i : ℕ) : MeasurePreserving (Q i) ((P : Measure Ω).prod P)
      ((P : Measure Ω).map id) := by
    unfold Q
    split
    · exact ⟨measurable_fst,by simp⟩
    · exact ⟨measurable_snd,by simp⟩
  have he : prefixJoin (Ω := Ω) l = (fun z i => Q i (z.1 i,z.2 i)) := by
    funext z i
    unfold Q prefixJoin
    split <;> rfl
  rw [he]
  refine ⟨measurable_pi_lambda _ (fun i => (hh i).measurable.comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))),?_⟩
  exact (Pieces.levelwise (P := P) id measurable_id Q hh).trans Measure.map_id

theorem prefixJoin_measurable {l : ℕ} {x : UnitTorus} {R : ℝ} {Y : (ℕ → Ω) → ℂ}
    (hY : Measurable[(rawInfo W (Metric.closedBall x R)).space] Y) (y : ℕ → Ω) :
    Measurable[sourceInfo W l x R] (fun z => Y (prefixJoin l (z,y))) := by
  apply hY.comp (f := fun z => prefixJoin l (z,y))
  apply Measurable.of_comap_le
  change MeasurableSpace.comap _ (MeasurableSpace.comap (rawRead W (Metric.closedBall x R))
    inferInstance) ≤ _
  rw [MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  apply rawPi
  intro i
  have hr : Measurable[sourceInfo W l x R] (fun (z : ℕ → Ω)
      (j : Fin (l+1) × RawTest (Metric.closedBall x R)) =>
        W.evaluate j.2.val (z j.1)) := Measurable.of_comap_le le_rfl
  change Measurable[sourceInfo W l x R] (fun z =>
    W.evaluate i.2.val (if i.1 ≤ l then z i.1 else y i.1))
  by_cases hi : i.1 ≤ l
  · simp only [if_pos hi]
    exact (measurable_pi_apply ((⟨i.1,Nat.lt_succ_of_le hi⟩ : Fin (l+1)),i.2)).comp hr
  · simp only [if_neg hi]
    exact measurable_const

end Board
end Gauge
end Critical.Shield.Method.Vary
end
