import PaperAlignment.EarlierNearAverage

/-! Exact inner direction match with an explicit square-root enlargement. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)




open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance iEarlierNearWidthMeasurable : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance iEarlierNearWidthBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open Metric Room

variable {ρ r : ℝ} (b : Seed.Cover r) (i : Fin b.n)

def motionWindow (M N θ : ℝ) := 2*(16*|M|+2)*N^(θ/2)

theorem earlier_velocity_inner (hj : j < endIndex) (X : TangentV) (h : Regime C N θ)
    (ht : 0 < θ) (hl : Real.log N ≤ N^(θ/2))
    (x : UnitTorus) {m₀ : ℝ} (hm : 2 ≤ m₀)
    (hr : 0 < r) (hn : m₀*r + motionWindow M N θ * rad j ≤ ρ) :
    ∀ᵐ z ∂twins W (testing ρ x), ∀ i, dist (b.center i) x ≤ m₀*r/2 →
      crudeCell b i (d.annularVelocity hj X z.1) = crudeCell b i (d.annularVelocity hj X z.2) := by
  let δ := (16*|M|+2)*N^(θ/2)
  have hc : 1 ≤ N^(θ/2) := Real.one_le_rpow d.fit.positive.le (by positivity)
  have hd : 0 ≤ δ := by unfold δ; have := zero_lt_one.trans_le hc; positivity
  have he : Tangent.Radii.window N M+2*annulus N θ+1 ≤ δ := by
    have hu := Nat.floor_le (by linarith only [hc] : 0 ≤ N^(θ/2)/2)
    have hM := mul_le_mul (le_abs_self M) hl (Real.log_pos d.fit.positive).le (abs_nonneg _)
    change 16*(M*Real.log N)+2*((⌊N^(θ/2)/2⌋₊:ℕ):ℝ)+1 ≤ δ
    unfold δ
    linarith only [hu,hM,hc]
  apply ae_all_iff.mpr
  intro i
  by_cases hi : dist (b.center i) x ≤ m₀*r/2
  · have hh (a : Fin (j+1)) : dist (b.center i) x + r + 2*δ/lattice N A θ (j+1) a ≤ ρ := by
      have ha := mul_le_mul_of_nonneg_left (d.fit.site_le h (Nat.le_of_lt_succ a.isLt) hj.le)
        (show 0 ≤ 2*δ by positivity)
      rw [div_eq_mul_inv _ (lattice N A θ (j+1) a:ℝ),lattice,inv_order (a.isLt.trans_le hj)]
      rw [show motionWindow M N θ = 2*δ by unfold motionWindow δ; ring] at hn
      linarith only [hn,ha,hi,mul_le_mul_of_nonneg_right hm hr.le]
    filter_upwards [d.earlier_same_velocity b i hj X he x hh] with z hz _
    exact hz
  exact .of_forall fun _ h => (hi h).elim

end Board
end Gauge
end Critical.Shield.Method.Vary