import PaperAlignment.EarlierProbeOuter
import PaperAlignment.EarlierAfford

/-! One integrable envelope for every pair of endpoints of the initial full row. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierProbeMeasureUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def earlierFirstTariff (q : Plan β) (A J F : ℝ) (i l : ℕ) :=
  initialCost β (earlierC q) (q.setup.potential*A^i) J ((1+2*F)*(2*A^(i+l+5)))

theorem earlier_first_moment (hn : 0 < n)
    (ht : Bound ν₀ n (h₀).width (A^5/s.startTime))
    (hg : ‖w.2.1.2.1‖ ≤ 1) (hS : (obsA).S ≤ A^i*s.startTime) (hJ : 0 ≤ J)
    (hη : η ≤ earlierDecay q/10) (hγ : η ≤ γ)
    (hp : RateProbes s K) (hj : (1+allGain m K)^(s.grid.firstFace y) ≤ A^l)
    (hD : 0 ≤ F) (x : UnitTorus) (R U : ℝ) :
    ∃ Y : ((ℕ → Ω) × (ℕ → Ω)) → ℝ,
      Bound (twins W (testing U x)) n Y (earlierFirstTariff q A J F i l) ∧
      ∀ p : (ℕ → Ω) × (ℕ → Ω), ∀ (V : Input),
        d.NearInputs e V x R (J*Real.exp (-(γ*(R/obsR)))) p.1 p.2 →
        d.firstCharge x R y p.1 p.2 V ≤
          F*(A^l*((h₀).width p.1+(h₀).width p.2))*shortSize s V*earlierDecayFloor η A (R/obsR) →
        ∀ a : PT, dist x a.1 ≤ R/240 → dist x a.2 ≤ R/240 →
        ‖d.earlierFirstEntry e V a p.2-d.earlierFirstEntry e V a p.1‖ ≤
          Y p * shortSize s V * earlierDecayFloor η A (R/obsR) := by
  have ha := s.pos
  have hb := q.setup.bound
  have hc : 0 < earlierC q := (Room.compact_pulse q).choose_spec.choose_spec.1
  have hT := s.startTime_pos
  let μ := twins W (testing U x)
  let H := (OffBall.rawInfo W (testing U x)).le
  have hh := initialCost_pair (ν:=μ) q.beta hc.le
    (by positivity : 0 ≤ q.setup.potential*A^i) hJ hn ht (Twin.first ν₀ H) (Twin.second ν₀ H)
    (by positivity : 0 ≤ (1+2*F)*A^(i+l)*s.startTime)
  rw [show (1+2*F)*A^(i+l)*s.startTime*(A^5/s.startTime+A^5/s.startTime) =
    (1+2*F)*(2*A^(i+l+5)) by rw [pow_add _ (i+l)];field_simp;ring] at hh
  refine ⟨_,hh,?_⟩
  intro p V h h₀' a hx hy
  exact d.earlier_first_delta e h hx hy hg hS hJ hη hγ hp hj hD h₀'

end Board
end Gauge
end Critical.Shield.Method.Vary