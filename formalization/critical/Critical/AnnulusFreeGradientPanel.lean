import Critical.AnnulusFreeColumnRate
import Critical.TangentSlotAvg
import Critical.AnnulusFreeMissingPlane

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularProjectedPanelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularProjectedPanelSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularProjectedPanelBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)


local notation "K₀" => localCap N θ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))


structure Patterns (hj : j < endIndex) (v : View (ord) N θ)
    (t : UnitTorus) (g κ Y : ℝ) : Prop where
  positive : 0 < κ
  small : decayPrice (div_pos positive (by norm_num : (0:ℝ) < 128)) ≤ N
  wide : 24 ≤ κ*M
  size : 0 ≤ Y
  cost : decayVolume positive * Y ≤ (K₀)/16
  point_cost : cellPrice N M * Y ≤ (K₀)/16
  regular : ∃ S : Set (ℕ → Ω), MeasurableSet S ∧ (ν₀).real S ≤ D₁ ∧
    (∀ᵐ z ∂ν₀, z ∉ S → v.Pattern t M g κ Y (d.rowTest hj.le z)) ∧
    ∀ i : C₁, ∀ᵐ z ∂Twin.law (ν₀) (OffBall.rawInfo W (closedBall (tile t i) ((σ₁)/4))).le,
      z.1 ∉ S → z.2 ∉ S → ∀ u,
        let a := beams (endLevel+1) (tile t i) ((σ₁)/4) u
        ∀ p ∈ FreeSum.patch (1/(ord:ℝ)) (M*Real.log N) 0,
        |(v.kernel (d.rowTest hj.le z.1 a - d.rowTest hj.le z.2 a) (View.baseAt t i p)).re| ≤
          (g*‖a‖)/N^11/(1/(ord:ℝ))^6

variable {d} {κ Y : ℝ}
omit [Nonempty Ω] in
theorem Patterns.track [NeZero (ord)] (hj : j < endIndex)
    {v : View (ord) N θ} {t : UnitTorus} (h : d.Patterns hj v t g κ Y)
    (hv : v.old = (1/(ord:ℝ))^2)
    (he : ∀ i T, d.cellProbe hj t i T = v.cellMean (M*Real.log N) t T i)
    (hr : d.RowBudget) (h₁ : Reading.report_bound.choose ≤ N) (hq : Shortage N θ M)
    (hu : θ ≤ 1) (hl : 100 ≤ Real.log N) (hg : 0 < g) (ht : g ≤ 1) (hM : 1 ≤ M) :
    d.TrackRates hj v t g (κ/128) := by
  obtain ⟨S,hS,hd,hz,_⟩ := h.regular
  have ha := hq.large.trans d.fit.low
  have hc := zero_lt_one.trans_le hq.low
  have hu' := cap_small hq hu
  have he' : localCap N θ ≤ Real.exp A := hu'.trans
    (d.fit.low.trans (by linarith only [Real.add_one_le_exp A]))
  have hcost := h.cost.trans (div_le_div_of_nonneg_right hu' (by norm_num : (0:ℝ) ≤ 16))
  have hn := zero_lt_one.trans_le hq.large
  have hm := d.column_maximum hr hj hv h₁ hq hu hl t
  refine ⟨by have := h.positive; positivity,h.small,?_,?_,?_⟩
  · intro i
    refine ⟨S,hS,?_,hd⟩
    filter_upwards [hz] with z hz
    intro hs
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
    intro u
    change |d.cellProbe hj t i (d.rowTest hj.le z u)| ≤ _
    rw [he]
    refine ((hz hs).cut h.positive h.size hg i u).trans ?_
    calc
      _ = decayVolume h.positive * Y * g * ‖u‖ := by ring
      _ ≤ ((K₀)/16)*g*‖u‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h.cost hg.le) (norm_nonneg u)
      _ = _ := by ring
  · intro i k
    refine projected_exception ha (historyExponent_nonneg m) hc he' hg ht hS hd
      ((d.cellRate_integrable hj t k).sub (d.fullRate_integrable hj v t k))
      (fun z => (hm k z).1)
      (beams (endLevel+1) (tile t i) ((σ₁)/16)) (beam_norm _ _ _)
      (show 0 ≤ g/N^11*Real.exp (-(κ/128)*FreeSum.separation t i k) by positivity) ?_
    filter_upwards [hz] with z hz
    intro hs u
    simp only [Pi.sub_apply,ContinuousLinearMap.sub_apply,cellRate,fullRate,
      ContinuousLinearMap.comp_apply,he,View.rawForm_apply]
    exact View.missing_plane (hz hs) h.positive h.size hq.large hcost hg hM h.wide i k u
  intro i k hk
  refine projected_exception ha (historyExponent_nonneg m) hc he' hg ht hS hd
    (d.fullRate_integrable hj v t k) (fun z => (hm k z).2)
    (beams (endLevel+1) (tile t i) ((σ₁)/16)) (beam_norm _ _ _)
    (show 0 ≤ g/N^11*Real.exp (-(κ/128)*FreeSum.separation t i k) by positivity) ?_
  filter_upwards [hz] with z hz
  intro hs u
  simp only [fullRate,ContinuousLinearMap.comp_apply,View.rawForm_apply]
  exact View.far_plane (hz hs) h.positive h.size hq.large hcost hg hM h.wide hk u

end Board
end Gauge
end Critical.Shield.Method.Vary
