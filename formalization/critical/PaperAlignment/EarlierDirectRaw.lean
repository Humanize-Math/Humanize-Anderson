import PaperAlignment.EarlierDirectMoment
import PaperAlignment.EarlierPairTest
import PaperAlignment.EarlierShort

/-! Full raw replacement for the bare derivative and all bounded insertion coefficients. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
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

variable {V : Input} {F : ℝ} {a : PT}



variable {γ η U : ℝ}


theorem compare_raw_earlier (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hp : m.Profiles) (hB : 0 < B) :
    ∃ D J γ η : ℝ, 1 ≤ D ∧ 0 < J ∧ 0 < γ ∧ 0 < η ∧
    ∀ n : ℕ, 0 < n → ∀ᶠ A in atTop,
    ∀ {N θ M : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ {t : ℝ} (e : s.Shot t), s.grid.firstFace t < s.grid.k → Alarm.Thermal.Slender t →
      ∀ (V : Input) (x : UnitTorus) {R U : ℝ}, D*Real.exp t ≤ R →
      R + 2*m.padding φ d.room.self_of_nhds.data.i s.grid (s.grid.firstFace t) ≤ U →
      let μ := twins W (testing U x)
      let G := d.room.self_of_nhds.safe (s.grid.firstFace t)
      let F := J*Real.exp (-(γ*(R/Real.exp t)))
      let a := d.point e
      (∀ᵐ p ∂μ, p.1 ∈ G → p.2 ∈ G → d.NearInputs e V x R F p.1 p.2 ∧
        ∀ b : PT, dist x b.1 ≤ R/240 → dist x b.2 ≤ R/240 →
        ∀ T : Op, ‖Reading.jump a p.2 T b - Reading.jump a p.1 T b‖ ≤
          2*earlierC q * F*(a.S*‖T‖)) ∧
      ∀ i : ℕ, a.S ≤ A^i*s.startTime →
      ∀ b : PT, dist x b.1 ≤ R/240 → dist x b.2 ≤ R/240 →
        let L := initialCost β (earlierC q) (q.setup.potential*A^i) J (2*A^(i+5))
        Capped (μ.restrict (G ×ˢ G)) n
          (fun p => d.bareEntry e V b p.2 - d.bareEntry e V b p.1)
          (L * shortSize s V * Real.exp (-(η*(R/Real.exp t)))) := by
  obtain ⟨D,J,γ,hD,hJ,hγ,hh⟩ := near_inputs W φ m B hp
  have hc : 0 < earlierDecay q := (Room.compact_pulse q).choose_spec.choose_spec.2.1
  refine ⟨D,J,γ,min (earlierDecay q/10) γ,hD,hJ,hγ,by positivity,?_⟩
  intro n hn
  filter_upwards [hh,Room.width_moment hn W φ m hB] with A he ht
  intro N θ M s w d hw hg t e hj hs V x R U hR hU μ G F a
  have hf := he d e hj hs V x hR hU
  constructor
  · filter_upwards [hf] with p hp hz hz'
    exact ⟨hp hz hz',fun _ hx hy => d.all_insertions_at e (hp hz hz') hx hy⟩
  intro i hi b hx hy
  exact d.bare_delta_moment e hn (ht _ d.room hw) hf hx hy hg hi hJ.le
    (min_le_left _ _) (min_le_right _ _)

#print axioms compare_raw_earlier
end Board
end Gauge
end Critical.Shield.Method.Vary