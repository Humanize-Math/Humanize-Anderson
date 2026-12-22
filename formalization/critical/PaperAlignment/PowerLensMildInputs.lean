import PaperAlignment.PowerLensOuter
import PaperAlignment.EarlierCollect
import PaperAlignment.EarlierBriefDriftRaw
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



variable {x : UnitTorus} {z z' : ℕ → Ω}
local notation "UV" => UnitTorusL2
local notation "Q₀" => C(UnitTorus,ℝ)
open Shot

local notation "obsR" => Real.exp y
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e


variable [StandardBorelSpace Ω] [Nonempty Ω]
set_option Elab.async false
def MildNearInputs {τ : ℝ} (hτ : 0 < τ) (V : Input) (x : UnitTorus) (R F : ℝ) (z z' : ℕ → Ω) :=
  Alarm.Thermal.Slender y ∧ 0 ≤ R ∧ 0 ≤ F ∧
  EarlierOn x R ((obsA).b.V z'-(obsA).b.V z) (F/(obsA).S) ∧
  (∀ u, dist x u ≤ R/240 →
    ‖(obsA).G z' (shortNormal (obsA) hτ u)-(obsA).G z (shortNormal (obsA) hτ u)‖ ≤ F/(obsA).S) ∧
  EarlierOn x R ((h₀).initialJet V s.surface z' - (h₀).initialJet V s.surface z) 0

theorem mild_near_inputs {τ : ℝ} (hτ : 0 < τ) (huτ : τ ≤ 1/100) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ D C γ : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {N θ M : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M)
      {t : ℝ} (e : s.Shot t), s.grid.firstFace t < s.grid.k → Alarm.Thermal.Slender t →
      ∀ (V : Input) (x : UnitTorus) {R U : ℝ}, D*Real.exp t ≤ R →
      R + 2*m.padding φ d.room.self_of_nhds.data.i s.grid (s.grid.firstFace t) ≤ U →
      ∀ᵐ p ∂twins W (testing U x),
        p.1 ∈ d.room.self_of_nhds.safe (s.grid.firstFace t) →
        p.2 ∈ d.room.self_of_nhds.safe (s.grid.firstFace t) →
        d.MildNearInputs e hτ V x R (C*Real.exp (-(γ*(R/Real.exp t)))) p.1 p.2 := by
  obtain ⟨D,C,γ,hD,hC,hγ,h⟩ := brief_raw_inputs hτ huτ W φ m B hp
  refine ⟨D,C,γ,hD,hC,hγ,?_⟩
  filter_upwards [h] with A he N θ M s w d t e hj hs V x R U hR hu
  let g := d.room.self_of_nhds
  have hr := (mul_pos (zero_lt_one.trans_le hD) (Real.exp_pos t)).trans_le hR
  have hb : 0 ≤ m.padding φ g.data.i s.grid (s.grid.firstFace t) := by
    unfold Method.padding
    exact le_trans (mul_nonneg g.data.i.positive.le φ.radius_nonneg) (le_max_left _ _)
  have hc : R + m.padding φ g.data.i s.grid (s.grid.firstFace t) ≤ U :=
    le_trans (by linarith only [hb] : _ ≤ R + 2*m.padding φ g.data.i s.grid (s.grid.firstFace t)) hu
  have hd : R/5 + 2*m.padding φ g.data.i s.grid (s.grid.firstFace t) ≤ U :=
    le_trans (add_le_add (by linarith only [hr] : R/5 ≤ R) le_rfl) hu
  filter_upwards [he g hj e.arc hs (x:=x) hR hc, g.twin_bare_jet d.room V hj x hd]
    with p hf hg hz hz'
  exact ⟨hs,hr.le,by positivity,hf.1,hf.2,hg hz hz'⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end


