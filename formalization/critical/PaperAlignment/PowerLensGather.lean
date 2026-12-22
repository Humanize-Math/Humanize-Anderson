import PaperAlignment.PowerLensTwin
import PaperAlignment.PowerLensLaw
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensGatherFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem short_refresh {K₁ E : ℝ} (hj : j < endIndex)
    (hu : δ < 1/100) (h : d.ShortIncoming hδ hj X C c K₁ H E)
    (hℓ : 1 ≤ M*Real.log N) (hC : 0 ≤ C) (hc : 0 < c) (hh : 0 ≤ H)
    (t : UnitTorus) (i : C₁) (p : PT) (h₁ : dist p.1 (tile t i) ≤ 3/2*((ell)*rad j)) :
    Bound (Twin.law ν₀ (d.localRead_le hj t i)) 128
      (fun z => d.sourceEntry hj X p z.1 - d.sourceEntry hj X p z.2)
      (2*cutoffPrice N M (C+8) (min (c/2) (1/64)) K₁ H E) := by
  let V := d.current hj.le hj.le X
  let D := fun z : (ℕ → Ω) × (ℕ → Ω) => V z.1 - V z.2
  let μ := Twin.law ν₀ (d.localRead_le hj t i)
  have hL := Twin.first ν₀ (d.localRead_le hj t i)
  have hR := Twin.second ν₀ (d.localRead_le hj t i)
  have hm := d.current_global_meas hj.le hj.le X
  have hmD : AEStronglyMeasurable D μ :=
    (hm.comp_quasiMeasurePreserving hL.quasiMeasurePreserving).sub
      (hm.comp_quasiMeasurePreserving hR.quasiMeasurePreserving)
  have hs (q : PT) : (fun z => Reading.shortReport (d.site hj.le).positive hδ (D z) q) =
      fun z => d.shortEntry hδ hj X q z.1 - d.shortEntry hδ hj X q z.2 := by
    funext z
    simp only [D,V,shortEntry,Reading.shortReport,physicalHeatSmoothedKernel,
      ContinuousLinearMap.sub_apply,inner_sub_right,mul_sub]
  have hy (q : PT) (hq : dist p q < (ell)*rad j/8) :
      Bound μ 128 (fun z => Reading.shortReport (d.site hj.le).positive hδ (D z) q)
        (2*cutoffPrice N M C (c/2) K₁ H E) := by
    rw [hs]
    refine d.short_local_twin hδ hj h hℓ hC hc hh t i q ?_
    have he := mul_pos (zero_lt_one.trans_le hℓ) (d.fit.pos hj.le)
    have hm₀ : dist p.1 q.1 < (ell)*rad j/8 := (le_max_left _ _).trans_lt hq
    rw [dist_comm] at hm₀
    linarith only [h₁,hm₀,he,dist_triangle q.1 p.1 (tile t i)]
  have hx (q : PT) :
      Bound μ 128 (fun z => Reading.shortReport (d.site hj.le).positive hδ (D z) q)
        (2*(N^C*H)) := by
    rw [hs,two_mul]
    exact ((h.size q).lift _ hL).sub ((h.size q).lift _ hR) (by decide)
  have hh' := Probe.localized (d.site hj.le).positive hδ hu hmD
    (d.fit.pos hj.le) (d.site_time hj.le) hℓ p hy hx
  have he : (fun z => Reading.report (d.site hj.le).positive (D z) p) =
      fun z => d.sourceEntry hj X p z.1 - d.sourceEntry hj X p z.2 := by
    funext z
    exact Reading.report_sub _ _ _ _
  rw [he] at hh'
  exact hh'.mono (by linarith only [probe_price (E:=E) (K₁:=K₁) (c:=c) d.fit.positive.le hℓ hC hh])

theorem short_reports {K₁ E E₀ : ℝ} (hj : j < endIndex)
    (hu : δ < 1/100) (h : d.ShortIncoming hδ hj X C c K₁ E₀ E)
    (hℓ : 1 ≤ M*Real.log N) (hC : 0 ≤ C) (hc : 0 < c) (he : 0 ≤ E₀)
    (hh : 0 ≤ H)
    (hcost : 2*cutoffPrice N M (C+8) (min (c/2) (1/64)) K₁ E₀ E ≤ N^(-80:ℝ)*H) :
    d.NearReports hj X H ∧ d.TightReports hj X H ∧ d.OffAxis hj X H := by
  have hn := d.fit.positive.le
  let F := cutoffPrice N M (C+8) (min (c/2) (1/64)) K₁ E₀ E
  have hp (e : ℝ) (he : -80 ≤ e) : 2*F ≤ N^e*H :=
    hcost.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn he) hh)
  refine ⟨?_,?_,?_⟩
  · intro _ S t i p h₁ _
    exact ((d.short_refresh hδ hj hu h hℓ hC hc he t i p h₁).capped.mono_measure
      Measure.restrict_le_self).mono (hp (-1/6) (by norm_num))
  · intro _ S t i p h₁ _
    exact (((d.short_refresh hδ hj hu h hℓ hC hc he t i p h₁).limit
      (by decide : 2 ≤ 128)).capped.mono_measure Measure.restrict_le_self).mono (hp (-64) (by norm_num))
  intro p h₁ _ S F'
  have hf := d.short_far hδ hj hu h hℓ hC he p h₁
  refine ⟨?_,?_⟩
  · exact (hf.mono_measure Measure.restrict_le_self).capped.mono
      (by have hw := hp (-15) (by norm_num);unfold F at hw;linarith only [hf.pos,hw])
  exact ((hf.limit (by decide : 2 ≤ 128)).mono_measure Measure.restrict_le_self).capped.mono
    (by linarith only [hf.pos,hcost])


end Board
end Gauge
end Critical.Shield.Method.Vary
end
