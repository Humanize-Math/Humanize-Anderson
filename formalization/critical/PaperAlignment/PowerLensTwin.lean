import PaperAlignment.PowerLensCurrency
import PaperAlignment.PowerLensLaw
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensTwinFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {K₁ E : ℝ}

theorem short_local_sample (hj : j < endIndex)
    (h : d.ShortIncoming hδ hj X C c K₁ H E)
    (hℓ : 1 ≤ M*Real.log N) (hC : 0 ≤ C) (hc : 0 < c) (hh : 0 ≤ H)
    (t : UnitTorus) (i : C₁) (q : PT) (hu : dist q.1 (tile t i) ≤ 2*((ell)*rad j)) :
    ∃ Y : (ℕ → Ω) → ℂ, Measurable[d.localRead hj t i] Y ∧
      Bound ν₀ 128 (fun z => d.shortEntry hδ hj X q z - Y z)
        (cutoffPrice N M C (c/2) K₁ H E) := by
  have he := zero_lt_one.trans_le hℓ
  rcases lt_or_ge ((ell)/2*rad j) (dist q.1 q.2) with hf|hn
  · refine ⟨fun _ => 0,measurable_const,?_⟩
    simp only [sub_zero]
    unfold cutoffPrice
    rw [show -(c/2)*(ell) = -c*((ell)/2) by ring]
    exact h.far _ (half_pos he) q hf
  have hp := d.fit.pos hj.le
  obtain ⟨Y,hY,hy⟩ := h.approx (8*(ell)) (by positivity) q
    (by rw [show 8*(ell)/8 = (ell) by ring];exact hn.trans (mul_le_mul_of_nonneg_right (half_le_self he.le) hp.le))
  obtain ⟨G,hG,hg⟩ := raw_complex_version (hY.mono (d.probe_window hj t i hu) le_rfl)
  have heq : (fun z => d.shortEntry hδ hj X q z - G z) =ᵐ[ν₀]
      (fun z => d.shortEntry hδ hj X q z - Y z) :=
    hg.symm.mono fun z hz => congrArg (fun r => d.shortEntry hδ hj X q z - r) hz
  have hN := zero_lt_one.trans d.fit.positive
  have hcost : C*N^C*Real.exp (-c*(8*(ell)))*H + Real.exp (-K₁*N)*E ≤
      cutoffPrice N M C (c/2) K₁ H E := by
    unfold cutoffPrice
    refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) (by positivity)) hh) le_rfl
    nlinarith only [mul_pos hc he]
  have hy' := hy.mono hcost
  exact ⟨G,hG,hy'.pos,hy'.measured.congr heq.symm,(eLpNorm_congr_ae heq).le.trans hy'.upper⟩

theorem short_local_twin (hj : j < endIndex)
    (h : d.ShortIncoming hδ hj X C c K₁ H E)
    (hℓ : 1 ≤ M*Real.log N) (hC : 0 ≤ C) (hc : 0 < c) (hh : 0 ≤ H)
    (t : UnitTorus) (i : C₁) (q : PT) (hu : dist q.1 (tile t i) ≤ 2*((ell)*rad j)) :
    Bound (Twin.law ν₀ (d.localRead_le hj t i)) 128
      (fun z => d.shortEntry hδ hj X q z.1 - d.shortEntry hδ hj X q z.2)
      (2*cutoffPrice N M C (c/2) K₁ H E) := by
  let F := d.shortEntry hδ hj X q
  obtain ⟨Y,hY,hf⟩ := d.short_local_sample hδ hj h hℓ hC hc hh t i q hu
  have hL := Twin.first ν₀ (d.localRead_le hj t i)
  have hR := Twin.second ν₀ (d.localRead_le hj t i)
  rw [two_mul]
  have hm := (((h.size q).lift _ hL).sub ((h.size q).lift _ hR) (by decide)).measured
  refine (((hf.lift _ hL).sub (hf.lift _ hR) (by decide))).major hm ?_
  filter_upwards [Twin.same ν₀ (d.localRead_le hj t i) hY] with z hz
  change ‖F z.1 - F z.2‖ ≤ ‖F z.1 - Y z.1 - (F z.2 - Y z.2)‖
  rw [hz,sub_sub_sub_cancel_right]


end Board
end Gauge
end Critical.Shield.Method.Vary
end
