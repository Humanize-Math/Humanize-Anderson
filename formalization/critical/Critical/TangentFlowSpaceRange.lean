import Critical.TangentFlowSpaceTrial
import Critical.TangentFlowSpaceAccept

/-! Transport through an annulus in the physical Fourier coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentFlowSpaceRangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


structure Reachable (q : Plan β) (N B θ c D : ℝ) : Prop where
  low : 8*((2+1)+B+1)+2 ≤ N
  count : 2*q.setup.loss.K ≤ N
  depth : 2*Real.log N + 1 ≤ Cubic.allowanceScale N
  weak : 2*Real.log N ≤ N
  usable : ∃ K : ℝ, Cubic.Warm.Ledger N K
  zone : Cubic.Warm.Covered N θ c D

variable {c F : ℝ}

theorem reachable (q : Plan β) (B : ℝ) (hc : 0 < c) (hf : 0 ≤ F) :
    ∀ᶠ N in atTop, ∀ {θ : ℝ}, θ ≤ 1/100000000 → Reachable q N B θ c F := by
  obtain ⟨K,hK⟩ := Cubic.Warm.ledger
  have he := (isLittleO_log_rpow_atTop
    (by norm_num : (0:ℝ) < 1/400000)).tendsto_div_nhds_zero.eventually
      (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))
  filter_upwards [eventually_ge_atTop (8*((2+1)+B+1)+2),
    eventually_ge_atTop (2*q.setup.loss.K),Cubic.largeScale,hK,Cubic.Warm.covered hc hf,he]
    with N hn hl hh hk hu ha θ ht
  have hp := zero_lt_one.trans_le hk.large
  have hr : Real.log N ≤ 1/4*Cubic.allowanceScale N :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mp ha
  have hh' : Cubic.allowanceScale N ≤ N :=
    Real.rpow_le_self_of_one_le hk.large (by norm_num)
  exact ⟨hn,hl,by linarith only [hr,hh.low],by linarith only [hr,hh.low,hh'],
    ⟨K,hk⟩,hu ht⟩

variable (h : Reachable q N B θ c F)
include h d

theorem total_duration (hr : Regime C N θ) {i : ℕ} (hi : i < endIndex) :
    Cubic.fare (fun _ => grading N) (indices i) (indices (i+1))
      (rtime i) (rtime (i+1)) ≤ Cubic.allowanceScale N := by
  have hn := zero_lt_one.trans d.fit.positive
  have hi' := (s.scheduled d.fit d.small hi).bound
  have ht := (hr.bounds d.fit hi).2.2
  have hk : (rtime (i+1)) - (rtime i) ≤ 2*Real.log N := by
    change Real.log (rad (i+1)) - Real.log (rad i) ≤ _
    rw [← Real.log_div (d.fit.pos hi).ne' (d.fit.pos hi.le).ne']
    refine (Real.log_le_log (div_pos (d.fit.pos hi) (d.fit.pos hi.le)) ht).trans ?_
    rw [Real.log_pow,Real.log_rpow hn]
    norm_num
    exact mul_le_of_le_one_left (Real.log_pos d.fit.positive).le d.fit.power_le
  have he : (∑ _l ∈ Finset.Ico (indices i) (indices (i+1)), grading N) ≤ 1 := by
    rw [Finset.sum_const, nsmul_eq_mul,Nat.card_Ico,grading,← div_eq_mul_inv]
    refine (div_le_one (by positivity)).mpr ?_
    have hl := (Nat.cast_le (α:=ℝ)).mpr ((Nat.sub_le _ (indices i)).trans hi')
    refine (hl.trans s.grid.count).trans ?_
    exact (mul_le_mul_of_nonneg_left d.fit.high q.setup.loss.pos.le).trans
      ((le_of_eq (by ring : q.setup.loss.K*(2*N) = 2*q.setup.loss.K*N)).trans
        ((mul_le_mul_of_nonneg_right h.count hn.le).trans_eq (sq N).symm))
  exact (add_le_add hk he).trans h.depth

theorem graded_jump : Real.exp (-A) ≤ grading N := by
  have hn := zero_lt_one.trans d.fit.positive
  rw [grading,Real.exp_neg]
  refine inv_anti₀ (by positivity) ?_
  rw [← Real.exp_log (by positivity : 0 < N^2),Real.exp_le_exp,Real.log_pow]
  simpa only [Nat.cast_ofNat] using h.weak.trans d.fit.low

theorem accepted_slice (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) :
    ∃ B' : ℝ, Cubic.Warm.Interval N θ c F (radiusTime y) B' := by
  have hn := h.low.trans d.fit.low
  have hs : Real.exp (-6*A) ≤ s.startTime :=
    micro_bottom (by norm_num) (s.start 0).hb hn (by rw [record_length];linarith only [s.pos])
  obtain ⟨K,hK⟩ := h.usable
  refine ⟨K,hK,h.zone,?_,?_⟩
  · have hh := (h₀).observation_time hj hy
    change Real.exp (- -y)^2 ≤ _ at hh
    rwa [neg_neg] at hh
  have hx : s.grid.t j ≤ radiusTime y := by
    have hh := (s.grid.onArc hj hy).before
    change s.grid.t j ≤ Real.exp (- -y)^2 at hh
    rwa [neg_neg] at hh
  exact (Real.exp_le_exp.mpr (by linarith only [d.fit.high] :
    -(12*N) ≤ -6*A)).trans (hs.trans ((s.grid.first j hj).trans hx))

end Board
end Gauge
end Critical.Shield.Method.Vary
