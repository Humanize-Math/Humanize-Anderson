import Critical.TangentFlowPulsePlate
import Critical.TransitMomentQuarter

/-! Uniform heat moments on actual plates, including the closed integer endpoint. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentPulseSupplyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source
open Tangent.Even
variable {rates : Contact.Rates} {e : TailRange}




open Scan

private theorem cold_data (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hT : TalentiSharpSobolev4) :
    ∀ᶠ l in atTop, ∀ J : ℝ, ∃ e : TailRange, e.z ≤ 1 ∧
      PeelControl W φ q m 2 B J (rateAt l) e ∧
        ∀ K : ℝ, 1 < (β/6)^(1/4:ℝ)*K → PrefixMode W φ q m 2 B J K (rateAt l) := by
  obtain ⟨D,_,h⟩ := uniform_pair_step W φ m 2 d.profiles d.moving hB
  filter_upwards [eventually_ge_atTop D] with l hD
  intro J
  obtain ⟨c,hc,he⟩ := PointCut.complete_from W φ m 2 B J (rateAt l)
    d.profiles d.moving hT zero_lt_one
  let e : TailRange := ⟨1,1,c,zero_lt_one,zero_lt_one,hc⟩
  have hu : e.z ≤ 1 := le_rfl
  obtain ⟨_,_,hs⟩ := PointCut.small_from W φ m 2 B J e d.profiles d.moving
    (by norm_num) hB hu zero_lt_one
  obtain ⟨_,hp⟩ := he e hu le_rfl (hs _)
  have ht := PointCut.control_from
    (MeanPath.first W φ m 2 J _ d.profiles d.moving hB hu)
    hp (h J _ e (hD.trans (le_max_right _ _)) hu)
  obtain ⟨_,h'⟩ := ht.prefix
  exact ⟨e,hu,ht,fun _ hK => h'.mixedMode hB d hK (ht.mixed hB d)
    (fun _ => ht.retained_anchors hB d)⟩

theorem supply_cold (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ 4*β) (hu : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ J in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, PlateEntries W φ m B J R C N := by
  obtain ⟨K,hK,hm,hk⟩ := fourfold_capacity q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ 4*β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh])
      (zero_le_one.trans hK)) hk
  obtain ⟨l,h⟩ := (cold_data W φ m hB d hT).exists
  have ht := (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id).const_mul_atTop
    (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually (large_height φ (rateAt l) q.beta (6*R)),
    eventually_gt_atTop (0:ℝ)] with J hJ hj
  obtain ⟨e,hz,hp,hmean⟩ := h (2*J)
  exact plate_entries hp hz d.moving d.profiles hu hj hR (by linarith only [hR,hJ]) hg
    (trusted (by norm_num) hB d hh hK hk' hT hp (hmean K hm))

end Room
end Gauge
end Critical.Shield.Method.Vary
