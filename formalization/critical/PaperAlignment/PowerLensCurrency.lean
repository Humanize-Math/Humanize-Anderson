import PaperAlignment.PowerLensIncoming
import PaperAlignment.PowerLensLaw
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensCurrencyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500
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



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

open Even.Pieces Metric
local notation "ell" => M*Real.log N

local notation "ord" => Tangent.Radii.order N A θ j
local notation "C₁" => FreeSum.Cell (ord)
variable {δ : ℝ} (hδ : 0 < δ)


theorem probe_price {K₁ E : ℝ} (hn : 1 ≤ N) (hℓ : 1 ≤ M*Real.log N) (hC : 0 ≤ C) (hh : 0 ≤ H) :
    cutoffPrice N M C (c/2) K₁ H E + 8*Real.exp (-(M*Real.log N)/64)*(N^C*H) ≤
      cutoffPrice N M (C+8) (min (c/2) (1/64)) K₁ H E := by
  let L := M*Real.log N
  let a := min (c/2) (1/64)
  have he : 0 ≤ L := zero_le_one.trans hℓ
  have hp := zero_lt_one.trans_le hn
  have hv : C*N^C*Real.exp (-(c/2)*L)*H ≤ C*N^C*Real.exp (-a*L)*H :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) he)) (by positivity)) hh
  have hg : Real.exp (-L/64) ≤ Real.exp (-a*L) :=
    Real.exp_le_exp.mpr ((le_of_eq (show -L/64 = -(1/64)*L by ring)).trans
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) he))
  have hw : (C+8)*N^C*Real.exp (-a*L)*H ≤ (C+8)*N^(C+8)*Real.exp (-a*L)*H := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn
        (by linarith : C ≤ C+8)) (by positivity)) (by positivity)) hh
  unfold cutoffPrice
  change _ ≤ (C+8)*N^(C+8)*Real.exp (-a*L)*H + _
  have hx := mul_le_mul_of_nonneg_right hg (show 0 ≤ N^C*H by positivity)
  change C*N^C*Real.exp (-(c/2)*L)*H + Real.exp (-K₁*N)*E +
    8*Real.exp (-L/64)*(N^C*H) ≤ _
  linarith only [hv,hx,hw]

theorem probe_gap {p q : PT} {l : ℝ}
    (hu : 0 < l) (h : l < dist p.1 p.2) (hq : dist p q < l/8) :
    l/2 < dist q.1 q.2 := by
  have h₁ : dist p.1 q.1 < l/8 := (le_max_left _ _).trans_lt hq
  have h₂ : dist p.2 q.2 < l/8 := (le_max_right _ _).trans_lt hq
  rw [dist_comm] at h₂
  linarith only [hu,h,h₁,h₂,dist_triangle p.1 q.1 p.2,dist_triangle q.1 q.2 p.2]

theorem short_far {K₁ E : ℝ} (hj : j < endIndex)
    (hu : δ < 1/100) (h : d.ShortIncoming hδ hj X C c K₁ H E)
    (hℓ : 1 ≤ M*Real.log N) (hC : 0 ≤ C) (hh : 0 ≤ H)
    (p : PT) (hf : (ell)*rad j < dist p.1 p.2) :
    Bound ν₀ 128 (d.sourceEntry hj X p)
      (cutoffPrice N M (C+8) (min (c/2) (1/64)) K₁ H E) := by
  have he := zero_lt_one.trans_le hℓ
  have hb (q : PT) (hq : dist p q < (ell)*rad j/8) :
      Bound ν₀ 128 (d.shortEntry hδ hj X q) (cutoffPrice N M C (c/2) K₁ H E) := by
    have hg : (ell)/2*rad j < dist q.1 q.2 := by
      rw [div_mul_eq_mul_div]
      exact probe_gap (mul_pos he (d.fit.pos hj.le)) hf hq
    unfold cutoffPrice
    rw [show -(c/2)*(ell) = -c*((ell)/2) by ring]
    exact h.far _ (half_pos he) q hg
  exact (Probe.localized (d.site hj.le).positive hδ hu
    (d.current_global_meas hj.le hj.le X) (d.fit.pos hj.le)
    (d.site_time hj.le) hℓ p hb h.size).mono (probe_price d.fit.positive.le hℓ hC hh)


end Board
end Gauge
end Critical.Shield.Method.Vary
end
