import Critical.TransitArcGreenOutsideFee
import Critical.TransitArcGreenOuterWhirl
import Critical.AnnulusFreeRareBand
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenOutsideFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance arcGreenOutsideSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcGreenOutsideBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

theorem green_outside (hj : j < endIndex) (hn₀ : 64 ≤ N) (hm : M ≤ A)
    {v : View (ord) N θ} (hv : v.old = (d.site hj.le).S)
    (hb : d.RowBudget) (h₁ : Reading.report_bound.choose ≤ N)
    (hq : Shortage N θ M) (hθ : 0 ≤ θ) (hu : θ ≤ 1) (hg : 0 < g) (hM : 1 ≤ M)
    (hc : Clearance N θ (c₁) (ord) (L₁))
    (hk : FreeSum.colours (FreeSum.depth N (c₁))^2 ≤ Q₀)
    (hd₀ : g/4 ≤ |d.rowDen hj|) (hH : 0 ≤ H) (hD : (load₀).D j X ≤ H)
    (hi : ∀ t, d.Genuine hj X H t)
    (hy : ∀ t, Bound (ν₀) 256 (fun z => d.stepDirection hj X z t) (Real.exp (26*A)*H))
    (ha : ∀ᵐ t ∂(volume : Measure UnitTorus), ∃ κ Y, d.Patterns hj v t g κ Y) :
    d.RemoteStep hj X H := by
  letI := d.slice_pos hj
  have hn := zero_lt_one.trans_le hq.large
  have hn' := hq.large
  have hd := (d.reading_nonnegative X j hj.le).1
  have hold : v.old = (1/(ord:ℝ))^2 := by rw [hv,d.site_time,one_div,inv_order hj]
  have hres : 0 ≤ reserve N H := by unfold reserve; positivity
  have hR : 0 ≤ (load₀).D j X + reserve N H/2 := by positivity
  have hres' : reserve N H ≤ H := by
    have hu' : N^(1/5000:ℝ)*N^(-1/8:ℝ) ≤ 1 := by
      rw [←Real.rpow_add hn]
      exact Real.rpow_le_one_of_one_le_of_nonpos hn' (by norm_num)
    unfold reserve
    linarith only [mul_le_mul_of_nonneg_right hu' hH,hH]
  have hR' : (load₀).D j X + reserve N H/2 ≤ 2*H := by
    linarith only [hres',hD,hH]
  intro hp
  filter_upwards [ha] with t ht
  intro p hdist
  obtain ⟨κ,Y,h⟩ := ht
  have hY : Y ≤ Q₀ := by
    have hc' : 1 ≤ cellPrice N M := by
      exact one_le_pow₀ (by linarith only [abs_nonneg (M*Real.log N)] : (1:ℝ) ≤ 2*(|M*Real.log N|+1))
    have h₀' := (le_mul_of_one_le_left h.size hc').trans h.point_cost
    have h₂ : K₀ ≤ Q₀ := by
      unfold localCap allowance
      exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith only [hθ])
    linarith only [h₀',h₂,hq.low]
  have hr : 1/(ord:ℝ) = rad j := by rw [one_div,inv_order hj]
  have hw := h.green_exterior hj hold hb h₁ hq hu hg hM hc hk hd₀ hR (hi t) (hy t) p
  have hd : M*Real.log N*(1/(ord:ℝ)) < dist p.1 p.2 := by rwa [hr]
  have hf := hw.mono (outside_fee hn₀ d.fit.low hm h.positive h.wide
    (by rw [hr];exact d.fit.pos hj.le) hd hθ hg hY hR hR' (historyExponent m))
  rw [hr] at hf
  have hpos := d.fit.pos hj.le
  rw [div_eq_inv_mul _ ((rad j)^6)]
  refine (hf.capped.mono_measure Measure.restrict_le_self).weighted (by positivity) ?_
  apply Eventually.of_forall
  intro z
  have he : v.old = (d.exactView hj hp).old := hv
  have heq : ∀ T, v.kernel T = (d.exactView hj hp).kernel T := by
    intro T
    have aux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a = b) :
        physicalHeatSmoothedKernel ha T = physicalHeatSmoothedKernel hb T := by
      subst b
      rfl
    exact aux _ _ (congrArg (· / 16) he)
  change ‖((d.exactView hj hp).kernel _ p).re‖ ≤ _ * ‖v.greenForm p _‖
  rw [View.greenForm_apply,hr,heq,norm_mul,Real.norm_of_nonneg (pow_nonneg hpos.le 6),
    inv_mul_cancel_left₀ (pow_pos hpos 6).ne']

end Board
end Gauge
end Critical.Shield.Method.Vary
