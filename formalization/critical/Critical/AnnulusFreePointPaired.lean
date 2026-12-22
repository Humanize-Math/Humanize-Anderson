import Critical.AnnulusFreeSaved
import Critical.AnnulusFreePointConditional

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFreePointPairedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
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

local instance annulusFreePointPairedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFreePointPairedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric

open Even FreeSum

local notation "ℓ₀" => M*Real.log N




def NearReports (hj : j < endIndex) (X : TangentV) (H : ℝ) : Prop :=
  forward (r₀) w.2.1.2.1 X ≠ 0 →
          let S := (h₀).safe (level s N θ j)
          ∀ (t : UnitTorus) (i : C₁) (p : PT), dist p.1 (tile t i) ≤ 3/2*((ℓ₀)*rad j) →
            dist p.2 (tile t i) ≤ 3/2*((ℓ₀)*rad j) →
            Capped ((Twin.law (ν₀) (d.localRead_le hj t i)).restrict (S ×ˢ S)) 128 (fun z =>
              Reading.report (d.site hj.le).positive (d.current hj.le hj.le X z.1) p -
                Reading.report (d.site hj.le).positive (d.current hj.le hj.le X z.2) p)
              (N^(-1/6:ℝ)*H)

private theorem off_current (hj : j < endIndex) (X : TangentV)
    (hx : forward (r₀) w.2.1.2.1 X = 0) : d.current hj.le hj.le X =ᵐ[ν₀] 0 := by
  have ht : Capped ν₀ 256 (fun z => (h₀).tangentJet (level s N θ j) z
      (forward (r₀) w.2.1.2.1 X)) 0 := by
    simpa only [hx,map_zero] using (Bound.zero (μ:=ν₀) (p:=256) (H:=Op)).capped
  have h : Capped ν₀ 256 (d.current hj.le hj.le X) 0 := by
    simpa only [hx,norm_zero,mul_zero,add_zero] using d.current_256 hj.le hj.le X ht
      (d.idle_charge hx hj.le _ (s.scheduled d.fit d.small hj.le).bound)
  obtain ⟨Y,hY,he⟩ := h
  have he₀ := hY.upper
  rw [ENNReal.ofReal_zero,nonpos_iff_eq_zero] at he₀
  have hZ := (eLpNorm_eq_zero_iff hY.measured (by norm_num : (256:ℝ≥0∞) ≠ 0)).mp (by
    simpa only [Nat.cast_ofNat] using he₀)
  have he' : d.current hj.le hj.le X =ᵐ[ν₀] 0 := by
    filter_upwards [he,hZ] with z h₁ h₂
    exact norm_le_zero_iff.mp (h₁.trans_eq h₂)
  exact he'

theorem ordinary_near (hj : j < endIndex) (t : UnitTorus) (i : C₁) (p : PT)
    (L : Op →L[ℝ] ℝ)
    (hL : ∀ T, ‖L T‖ ≤ cellPrice N M * ‖Reading.report (d.site hj.le).positive T p‖)
    (ht : θ ≤ 1/100000000) (hq : Shortage N θ M) (hh : 0 ≤ H)
    (hr : d.NearReports hj X H)
    (h₁ : dist p.1 (tile t i) ≤ 3/2*((ℓ₀)*rad j))
    (h₂ : dist p.2 (tile t i) ≤ 3/2*((ℓ₀)*rad j)) :
    let S := (h₀).safe (level s N θ j)
    Capped ((Twin.law (ν₀) (d.localRead_le hj t i)).restrict (S ×ˢ S)) 128 (fun z =>
      L (d.rowDirection hj.le X z.1) - L (d.rowDirection hj.le X z.2)) (N^(-1/7:ℝ)*H) := by
  intro S
  let V := d.current hj.le hj.le X
  have hn := zero_lt_one.trans_le hq.large
  have hc : 0 ≤ cellPrice N M := by unfold cellPrice; positivity
  have hS : MeasurableSet S := (h₀).safe_meas (s.scheduled d.fit d.small hj.le).bound
  suffices hh' : Capped ((Twin.law (ν₀) (d.localRead_le hj t i)).restrict (S ×ˢ S)) 128
      (fun z => L (V z.1 - V z.2)) (N^(-1/7:ℝ)*H) by
    refine hh'.major ?_
    filter_upwards [ae_restrict_mem (hS.prod hS)] with z hz
    rw [d.row_direction_at hj.le X _ hz.1,d.row_direction_at hj.le X _ hz.2,
      ← map_sub,sub_sub_sub_cancel_right]
  by_cases hx : forward (r₀) w.2.1.2.1 X = 0
  · have he := d.off_current hj X hx
    let e := d.localRead_le hj t i
    refine ((Bound.zero (p:=128) (H:=ℝ)).capped.mono (show 0 ≤ N^(-1/7:ℝ)*H by positivity)).major ?_
    filter_upwards [ae_restrict_of_ae ((Twin.first (ν₀) e).quasiMeasurePreserving.ae he),
      ae_restrict_of_ae ((Twin.second (ν₀) e).quasiMeasurePreserving.ae he)] with z hz hz'
    unfold V
    rw [hz,hz']
    simp
  have hcash : cellPrice N M ≤ allowance N θ := by linarith only [hq.cash,hc]
  have hprice : cellPrice N M * (N^(-1/6:ℝ)*H) ≤ N^(-1/7:ℝ)*H := by
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hcash
      (by positivity : 0 ≤ N^(-1/6:ℝ))).trans ?_) hh
    rw [allowance,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hq.large (by linarith only [ht])
  refine ((hr hx t i p h₁ h₂).weighted hc ?_).mono hprice
  refine .of_forall fun z => (hL _).trans_eq ?_
  have he : Reading.report (d.site hj.le).positive (V z.1 - V z.2) p =
      Reading.report (d.site hj.le).positive (V z.1) p -
      Reading.report (d.site hj.le).positive (V z.2) p := by
    simp only [Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
      inner_sub_right,mul_sub]
  rw [he]

end Board
end Gauge
end Critical.Shield.Method.Vary
