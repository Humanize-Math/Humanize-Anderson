import Critical.TransitArcGreenWeight
import Critical.TransitArcGreenStep
import Critical.AnnulusFreeGradientPanel
import Critical.AnnulusFreeTwinPaid
import Critical.AnnulusFreeTwinTrack
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenExteriorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance arcGreenExteriorSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcGreenExteriorBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)


local notation "K₀" => localCap N θ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))


local notation "Q₀" => allowance N θ
open Even
variable {κ Y : ℝ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem outside_maximum (hr : d.RowBudget) (hj : j < endIndex)
    {v : View (ord) N θ} (hv : v.old = (1/(ord:ℝ))^2)
    (h₁ : Reading.report_bound.choose ≤ N) (p : PT) (z : ℕ → Ω) :
    ‖(v.greenForm p).comp (d.rowTest hj.le z)‖ ≤ M₀ := by
  have he : N ≤ Real.exp A := d.fit.low.trans (by linarith only [Real.add_one_le_exp A])
  have ha := v.active
  have hm : ‖v.greenForm p‖ ≤ Real.exp A*Real.exp A := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
    intro T
    exact (View.greenForm_max hv p T).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (h₁.trans he) ((by linarith only [v.spans,v.small] : v.old ≤ 1).trans
        (Real.one_le_exp_iff.mpr s.pos.le)) ha.le (Real.exp_pos A).le) (norm_nonneg _))
  refine ((v.greenForm p).opNorm_comp_le (d.rowTest hj.le z)).trans <|
    (mul_le_mul hm (d.rowTest_cost hr hj.le z) (norm_nonneg (d.rowTest hj.le z)) (by positivity)).trans_eq ?_
  rw [Shot.speed,←Real.exp_add,←Real.exp_add]
  congr 1
  ring

variable {d} in
theorem Patterns.green_exterior [NeZero (ord)] (hj : j < endIndex)
    {v : View (ord) N θ} {t : UnitTorus} (h : d.Patterns hj v t g κ Y)
    (hv : v.old = (1/(ord:ℝ))^2)
    (hr : d.RowBudget) (h₁ : Reading.report_bound.choose ≤ N)
    (hq : Shortage N θ M) (hu : θ ≤ 1) (hg : 0 < g) (hM : 1 ≤ M)
    (hc : Clearance N θ (c₁) (ord) (L₁))
    (hk : FreeSum.colours (FreeSum.depth N (c₁))^2 ≤ Q₀)
    (hd₀ : g/4 ≤ |d.rowDen hj|) (hR : 0 ≤ ((load₀).D j X + reserve N H/2)) (hi : d.Genuine hj X H t)
    (hy : Bound (ν₀) 256 (fun z => d.stepDirection hj X z t) (Real.exp (26*A)*H))
    (p : PT) :
    let δ := Real.exp (-κ*(dist p.1 p.2/(1/(ord:ℝ))))
    Bound (ν₀) 128 (fun z => v.greenForm p (d.rowTest hj.le z (d.stepDirection hj X z t)))
      (2*(g*δ/N^10+g*δ*Y)*((Q₀)^6*((N^θ)⁻¹*(((load₀).D j X + reserve N H/2))/g)) +
        ((M₀)*(Real.exp (26*A)*H))*Real.exp (-((historyExponent m+62)*A))) := by
  intro δ
  obtain ⟨i,hp⟩ := View.closure_tile (ord) t p.1
  have hw : (σ₁) ≤ (FreeSum.depth N (c₁):ℝ)/(ord:ℝ) :=
    (le_mul_of_one_le_left hc.width.le (show (1:ℝ) ≤ 2 by norm_num)).trans hc.distance
  have hl₀ : 1 ≤ Q₀ := le_trans (by norm_num : (1:ℝ) ≤ 4096) hc.large
  have hcost : Y ≤ N/16 := by
    have hc' : 1 ≤ cellPrice N M := by
      exact one_le_pow₀ (by linarith only [abs_nonneg (M*Real.log N)] : (1:ℝ) ≤ 2*(|M*Real.log N|+1))
    exact (le_mul_of_one_le_left h.size hc').trans (h.point_cost.trans
      (div_le_div_of_nonneg_right (cap_small hq hu) (by norm_num)))
  obtain ⟨S,hS,hd,hz,_⟩ := h.regular
  have hl' := hq.scale
  have he' : (fun z => d.stepDirection hj X z t) = whirl (d.slice_order hj)
      (fun i z => (Shot.factor A (r₀) w.2.1.2.1 X)*d.rowValue hj X t i z) (d.rowNoise hj t) (d.rowBasis hj t)
      (fun i z => (Shot.factor A (r₀) w.2.1.2.1 X) • d.rowGradient hj X t i z) (d.rowDen hj) :=
    funext fun z => (whirl_scale _ _ _ _ _ _ _ z).symm
  have ht : StronglyMeasurable (fun z => d.stepDirection hj X z t) :=
    ((d.twist_meas hj X).comp_measurable
      (measurable_const (a:=t) |>.prodMk measurable_id)).const_smul (Shot.factor A (r₀) w.2.1.2.1 X)
  have hm : StronglyMeasurable (fun z => d.rowTest hj.le z (d.stepDirection hj X z t)) :=
    (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
      ((d.rowTest_regular hj.le).1.prodMk ht)
  exact green_weight (d.slice_order hj) (d.rowDen hj) i hi.unit hc.width.le
    (d.beams_basis hj t hl') (d.beams_primitive hj X t hl') h.positive hq.large hg
    h.small h.size hcost hM h.wide p hp (Real.exp_pos _) le_rfl hz hS hd (Real.exp_pos _).le
    (d.outside_maximum hr hj hv h₁ p)
    ((aperture_card hw).trans hk) hl₀ (d.beams_budget hj t hl' hi hc hg hR hd₀)
    _ hy ((v.greenForm p).continuous.comp_stronglyMeasurable hm).measurable he'

end Board
end Gauge
end Critical.Shield.Method.Vary
