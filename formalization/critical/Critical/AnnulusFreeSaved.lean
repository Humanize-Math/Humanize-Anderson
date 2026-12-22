import Critical.AnnulusFreeMeanSymm
import Critical.AnnulusFreePairedReport
import Critical.AnnulusFreeIdleTape
import Critical.AnnulusFreeShortage
import Critical.AnnulusFreeRowPayment
import Critical.SpatialRestartReadFinish
import Critical.AnnulusFreeAllowance







noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularWhirlSavedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularWhirlSavedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularWhirlSavedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric

open Even FreeSum

local notation "ℓ₀" => M*Real.log N




omit [Nonempty Ω] in
theorem saved_law (hj : j < endIndex) (t : UnitTorus) (i : C₁) :
    d.savedLaw hj t i = Twin.law (ν₀) (d.localRead_le hj t i) := rfl

theorem saved_difference (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁)
    {z z' : ℕ → Ω} (hz : z ∈ (h₀).safe (level s N θ j))
    (hz' : z' ∈ (h₀).safe (level s N θ j)) :
    d.centeredMeasurement hj X t i z - d.centeredMeasurement hj X t i z' =
      d.cellProbe hj t i (d.current hj.le hj.le X z - d.current hj.le hj.le X z') := by
  rw [centeredMeasurement,centeredMeasurement,d.row_direction_at hj.le X z hz,
    d.row_direction_at hj.le X z' hz',← map_sub,sub_sub_sub_cancel_right]

def SavedWindows (X : TangentV) (j : ℕ) (H : ℝ) : Prop :=
  ∀ hj : j < endIndex, ∀ t : UnitTorus, ∀ i : FreeSum.Cell (Tangent.Radii.order N A θ j),
    d.SavedPair hj X t i (N^(-1/7:ℝ)*H)

def RowClips (X : TangentV) (j : ℕ) (H : ℝ) : Prop :=
  ∀ hj : j < endIndex, ∀ᵐ t ∂(volume : Measure UnitTorus), ∀ i : FreeSum.Cell (Tangent.Radii.order N A θ j),
    d.Overflow hj X t i (N^(-1/7:ℝ)*H)

private theorem cell_small (hshort : Shortage N θ M) :
    cellPrice N M ≤ allowance N θ := by
  linarith only [hshort.cash,show 0 ≤ cellPrice N M by unfold cellPrice; positivity]

theorem save_pairs (hj : j < endIndex) (X : TangentV) (ht : θ ≤ 1/100000000)
    (hshort : Shortage N θ M) (hM : 1 ≤ M) (hh : 0 ≤ H)
    (hs : forward (r₀) w.2.1.2.1 X ≠ 0 →
          let S := (h₀).safe (level s N θ j)
          ∀ (t : UnitTorus) (i : C₁) (p : PT), dist p.1 (tile t i) ≤ 3/2*((ℓ₀)*rad j) →
            dist p.2 (tile t i) ≤ 3/2*((ℓ₀)*rad j) →
            Capped ((d.savedLaw hj t i).restrict (S ×ˢ S)) 128 (fun z =>
              Reading.report (d.site hj.le).positive (d.current hj.le hj.le X z.1) p -
                Reading.report (d.site hj.le).positive (d.current hj.le hj.le X z.2) p)
              (N^(-1/6:ℝ)*H)) : d.SavedWindows X j H := by
  intro _ t i
  have hn := zero_lt_one.trans_le hshort.large
  by_cases hx : forward (r₀) w.2.1.2.1 X = 0
  · exact d.idle_twin hj X t i hx (by positivity)
  have hc : cellPrice N M * (N^(-1/6:ℝ)*H) ≤ N^(-1/7:ℝ)*H := by
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (cell_small hshort)
      (by positivity : 0 ≤ N^(-1/6:ℝ))).trans ?_) hh
    rw [allowance,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hshort.large (by linarith only [ht])
  have he := d.saved_average hj X t i (by positivity : 0 ≤ N^(-1/6:ℝ)*H)
    (one_le_mul_of_one_le_of_one_le hM hshort.scale) (hs hx t i)
  exact Capped.mono he hc

theorem projectedShift_eq (hm : MovingProbes m) (hj : j ≤ endIndex) (X : TangentV) :
    d.projectedShift hj X = 0 := by
  let p := s.scheduled d.fit d.small hj
  exact sub_eq_zero.mpr (p.expected_projected (h₀) d.room hm (r₀) X)

variable {d}
theorem SavedWindows.cells (h : d.SavedWindows X j H) (hclip : d.RowClips X j H) (hmv : MovingProbes m)
    (hj : j < endIndex)
    (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (hr : Regime C N θ) (hb : d.RowBudget) (hn : 64 ≤ N) (hh : 0 ≤ H)
    (ht : θ ≤ 1/100000000) (hq : 4096 ≤ allowance N θ)
    (hshort : Shortage N θ M) (hm : d.Retention)
    (hhi : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (he : (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hu : (d.exactView hj hp).envelope ≤ 8*N^(1/1000:ℝ)) :
    let v := d.exactView hj hp
    ∀ᵐ t ∂(volume : Measure UnitTorus), ∀ i : C₁,
      Measurable (fun z => v.cellMean (ℓ₀) t (d.readRoot hj.le X z) i) →
      Bill ((ν₀).restrict ((h₀).safe (level s N θ (j+1)))) (fun z =>
        v.cellMean (ℓ₀) t (d.readRoot hj.le X z) i -
          Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i z)
        (((reserve N H/2)/(2+4*v.envelope))/8) := by
  intro v
  filter_upwards [hclip hj] with t hitem
  intro i hi
  have hov := hitem i
  have hd : |d.cellProbe hj t i (d.projectedShift hj.le X)| ≤ N^(-1/7:ℝ)*H := by
    have hn' := zero_lt_one.trans_le hshort.large
    rw [d.projectedShift_eq hmv, map_zero,abs_zero]
    positivity
  have hc : cellPrice N M ≤ N := by
    refine (cell_small hshort).trans ?_
    rw [allowance]
    exact (Real.rpow_le_rpow_of_exponent_le hshort.large
      (by linarith only [ht] : θ/128 ≤ 1)).trans_eq (Real.rpow_one _)
  have hpay := d.collapse_saved hj X t i hb hm hhi hf hn hc he (h hj t i) hov
  exact (d.row_installment hj hp hr X t i hpay hi hd).mono
    (receiver_price hn hh ht hq v.envelope_nn hu)

end Board
end Gauge
end Critical.Shield.Method.Vary
