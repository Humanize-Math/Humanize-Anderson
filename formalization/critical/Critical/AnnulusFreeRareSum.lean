import Critical.AnnulusFreeRareBand

import Critical.AnnulusFreeRareExterior
import Critical.AnnulusFreeRareWire

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusRareSumFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




open Even Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annulusRareSumSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusRareSumBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


local notation "c₁" => 256*(1+|M|)


local notation "ℓ₀" => M*Real.log N


open Metric
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local instance annulusRareSumVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩


theorem capped_exterior [NeZero (ord)] (hj : j < endIndex)
    (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (hN₀ : 14688 ≤ N) (hbig : 4*N^260 ≤ Real.exp N) (hord : (ord:ℝ) ≤ Real.exp (2*A))
    (hk : View.bufferConstant ≤ N) (hh : 0 ≤ H)
    (ht : θ ≤ 1/100000000) (hP : SamplingBudget β N θ (c₁))
    (hw : (ord:ℝ)*(d.exactView hj hp).w ≤ 2*Real.exp 1*N^θ)
    (hr : d.RemoteRoot hj X H)
    (hs : d.RemoteStep hj X H) :
    let v := d.exactView hj hp
    ∀ᵐ t ∂(volume : Measure UnitTorus),
      v.Exterior ((ν₀).restrict ((h₀).safe (level s N θ (j+1))))
        (fun z => d.readRoot hj.le X z + d.rowTest hj.le z (d.stepDirection hj X z t)) (ℓ₀)
        ((reserve N H/2)/(2+4*v.envelope)) := by
  intro v
  have hn : 64 ≤ N := by linarith
  have hu := hw
  have hN : 0 < N := by linarith
  have hk' : 1 ≤ N := by linarith
  have hc : (ord:ℝ)*v.w ≤ 8*N^θ := by
    refine hu.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have half : Real.exp ((1:ℝ)/2) ≤ 2 := by
      rw [show (1:ℝ)/2 = -(-(1/2)) by ring,Real.exp_neg,inv_eq_one_div,div_le_iff₀ (by positivity)]
      linarith only [Real.add_one_le_exp (-(1:ℝ)/2)]
    have he := pow_le_pow_left₀ (Real.exp_pos _).le half 2
    rw [sq,←Real.exp_add,add_halves] at he
    linarith only [he]
  have h8 : 8 ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) hN.le]
    linarith
  have ht' : N^θ ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hk' (by linarith only [ht])
  have hw : (ord:ℝ)*v.w ≤ N :=
    hc.trans ((mul_le_mul h8 ht' (by positivity) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hN.le))

  filter_upwards [hs hp,d.step_regular hj X] with t hs' hme
  let V := fun z => d.readRoot hj.le X z + d.rowTest hj.le z (d.stepDirection hj X z t)
  have hm : StronglyMeasurable V := (d.readRoot_strong hj.le X).add hme.1
  have hcost : (reserve N H/2)/(2+4*v.envelope) =
      (N^(1/5000:ℝ)*N^(-1/8:ℝ)*H/8/2)/(2+4*v.envelope) := by unfold reserve; ring
  rw [hcost]
  refine View.exterior_buffer hN₀ d.fit.low d.fit.high hbig hord hk hh
    (v.envelope_limit hn ht hP.price hu) hw ?_
  intro p h
  rw [one_div,inv_order hj] at h ⊢
  have he : Continuous (fun T => (v.kernel T p).re) := by
    unfold View.kernel physicalHeatSmoothedKernel
    fun_prop
  have hm' := (he.comp_stronglyMeasurable hm).aestronglyMeasurable
    (μ:=(ν₀).restrict ((h₀).safe (level s N θ (j+1))))
  have h₁ := ((hr hp p h).add (hs' p h) (by decide))
  have h₂ := Capped.bound (f:=fun z => (v.kernel (V z) p).re) (h₁.major (.of_forall fun z => by
    unfold V v
    simp only [View.kernel,physicalHeatSmoothedKernel,ContinuousLinearMap.add_apply,
      inner_add_right,Complex.add_re,le_refl])) hm'
  rw [two_mul]
  simpa only [Nat.cast_ofNat] using h₂.upper

end Board
end Gauge
end Critical.Shield.Method.Vary
