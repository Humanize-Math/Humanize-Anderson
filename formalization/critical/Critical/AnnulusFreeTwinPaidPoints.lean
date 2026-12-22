import Critical.AnnulusFreeTwinFields
import Critical.AnnulusFreeTwinLine
import Critical.AnnulusFreeTwinPaid









noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularTwinPaidPointsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1600000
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

local instance annularTwinPaidPointsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularTwinPaidPointsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)


local notation "K₀" => localCap N θ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))



local notation "u₀" => Real.exp (-((historyExponent m+62)*A))

local notation "Q₀" => allowance N θ
variable {d} {κ Y : ℝ}

theorem Patterns.localize [NeZero (ord)] (hj : j < endIndex)
    {v : View (ord) N θ} {t : UnitTorus} (h : d.Patterns hj v t g κ Y)
    (hold : v.old = (1/(ord:ℝ))^2)
    (hr : d.RowBudget) (h₁ : Reading.report_bound.choose ≤ N) (hq : Shortage N θ M)
    (hu : θ ≤ 1) (hl : 100 ≤ Real.log N) (hg : 0 < g) (ht : g ≤ 1) (hM : 1 ≤ M)
    (hc : Clearance N θ (c₁) (ord) (L₁))
    (hk : FreeSum.colours (FreeSum.depth N (c₁))^2 ≤ allowance N θ)
    (hd₀ : g/4 ≤ |d.rowDen hj|) (hi : d.Genuine hj X H t)
    {H₁ : Set (ℕ → Ω)} (hM₁ : MeasurableSet H₁) (hH : ∀ᵐ z ∂ν₀, z ∈ H₁)
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hh : 0 ≤ H) (hD : (load₀).D j X ≤ H)
    (hga : 1 ≤ g*A) (hn : 64 ≤ N) (hs : 0 < θ)
    (hσ : normal256 ≤ N) (hτ : Turn.stop ≤ N)
    {ε : ℝ} (hε : 153*H/N^5 ≤ ε/2) (S : Set (ℕ → Ω))
    {F : (ℕ → Ω) → Op} (hf : Fields (OffBall.regions W) t (σ₁) (allowance N θ*((load₀).D j X + reserve N H/2)/8)
      S v (M*Real.log N) ε F) :
    (0 < ε → PointChecks (OffBall.regions W) t (σ₁)
      (allowance N θ*((load₀).D j X + reserve N H/2)/8)
      H₁ S v (M*Real.log N) ((K₀)/8*g) ε
      F (fun z => d.rowTest hj.le z (d.stepDirection hj X z t))
      (fun z => d.stepDirection hj X z t)) ∧
    (ε ≤ 0 → LocalSamples (OffBall.regions W) t (σ₁)
      (allowance N θ*((load₀).D j X + reserve N H/2)/8)
      H₁ S v (M*Real.log N) ((K₀)/8*g) ε
      F (fun z => d.rowTest hj.le z (d.stepDirection hj X z t))
      (fun z => d.stepDirection hj X z t)) := by
  have hp := hf.lift (U:=fun z => d.rowTest hj.le z (d.stepDirection hj X z t))
    (H₀:=H₁) (Y:=fun z => d.stepDirection hj X z t) (c:=(K₀)/8*g) (by
      intro p hp
      have hq' := h.points hj hold hr h₁ hq hu hg hM hp
      exact ⟨_,hq'.paid hj hq hu hl hg ht hc hk hd₀ hi hM₁ hH hv hh hD hga hn hs hσ hτ hε S⟩)
  refine ⟨fun _ => hp,?_⟩
  intro he
  have hN := zero_lt_one.trans_le hq.large
  have hh' : H = 0 := by
    have hu' := (div_le_iff₀ (show 0 < N^5 by positivity)).mp (hε.trans (by linarith : ε/2 ≤ 0))
    rw [zero_mul] at hu'
    linarith only [hu',hh]
  have hD₁ := (d.reading_nonnegative X j hj.le).1
  have hz : (fun z => d.stepDirection hj X z t) =ᵐ[ν₀] 0 := by
    have hy := d.step_256 hj t hn hl hh hv hg hga hd₀ hσ hτ
    refine (eLpNorm_eq_zero_iff hy.measured (show (↑(256:ℕ) : ℝ≥0∞) ≠ 0 by norm_num)).mp ?_
    exact le_antisymm (hy.upper.trans_eq (by simp only [hh',mul_zero,ENNReal.ofReal_zero])) bot_le
  have hres : reserve N H = 0 := by simp [reserve,hh']
  have hn' : (0:ℝ) < ord := by exact_mod_cast NeZero.pos _
  exact hp.dormant hn' (mul_pos (zero_lt_one.trans_le hM) (zero_lt_one.trans_le hq.scale))
    (by rw [hres,le_antisymm (hD.trans_eq hh') hD₁]; simp)
    (by have hu' : 0 ≤ ε/2 := (by positivity : 0 ≤ 153*H/N^5).trans hε; linarith)
    hM₁ (d.step_measured hj X t) hz (fun V => (OffBall.rawInfo W V).le)

end Board
end Gauge
end Critical.Shield.Method.Vary
