import Critical.TangentThermalPreselect
import Critical.AnnulusEvenSpent
import Critical.TangentSweepTime
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepSelectionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2800000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]



open RealAxis.HeatSymbol
variable {r n k : ℕ}

def sweepLength (n r : ℕ) := 2*r+2*n*r

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem sweep_lag (hk : k ≤ endIndex) (hN : 4 ≤ N) (hr : 2 ≤ θ*r)
    (hi : i+2*r ≤ k) :
    4*(d.site (show i ≤ endIndex by omega)).S ≤ radiusTime (sweepLog A (rtime k)) := by
  have ha := hN.trans d.fit.low
  have hn := s.rolling_good.2.1.1
  have hs : (⌊A⌋₊:ℝ) ≤ A := Nat.floor_le s.pos.le
  rw [d.site_time,sweep_time hn,radiusTime,Real.exp_log (d.fit.pos hk),le_div_iff₀ (by positivity)]
  have he := d.fit.stride hN hr (i:=i) le_rfl (show i+r ≤ endIndex by omega)
  have he' := d.fit.stride hN hr (i:=i+r) (show (i+r)+r ≤ k by omega) hk
  have hc : 4 ≤ A^2 := by nlinarith only [ha]
  rw [mul_comm (4*(rad i)^2)]
  exact (mul_le_mul (pow_le_pow_left₀ hn.le hs 2)
    ((mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans he)
    (by positivity) (sq_nonneg _)).trans he'

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem sweep_face (h : Regime C N θ) (hk : k ≤ endIndex) (hi : i ≤ k) (hi' : k ≤ i+r) :
    s.grid.t (indices k+1) ≤ A^(historyWidth r) * rad i^2 := by
  have hv : rad k^2 ≤ A^(4*(r+2)) * rad i^2 := (d.fit.site_ratio h hi hk).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (d.fit.positive.le.trans d.fit.low)
      (Nat.mul_le_mul_left 4 (show k-i ≤ r+2 by omega))) (sq_nonneg _))
  have hl := d.level_open hk
  have hw := (s.grid.onArc hl.le (s.scheduled d.fit d.small hk).arc).before
  change s.grid.t (indices k) ≤ time (-(rtime k)) at hw
  rw [time,neg_neg,Real.exp_log (d.fit.pos hk)] at hw
  have hh : 1 + q.setup.g ≤ A := by linarith only [q.setup.step,q.setup.small,s.large]
  rw [historyWidth,pow_succ,mul_comm (A^_),mul_assoc]
  exact (s.grid.step (indices k) hl).2.trans (mul_le_mul hh (hw.trans hv) (s.grid.pos _).le s.pos.le)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem sweep_selection (h : Regime C N θ) (hk : k ≤ endIndex)
    (hN : 4 ≤ N) (hr : 2 ≤ θ*r) (hn : sweepLength n r ≤ k)
    (p : Ends) {z : ℕ → Ω}
    (hz : Cloud.CompactPast s.grid (fun r => (h₀).mask r z)
      (indices k) n (historyWidth (sweepLength n r)) A) :
    ∃ i, ∃ hi : i+2*r ≤ k, k ≤ i + sweepLength n r ∧
      d.absent (show i ≤ endIndex by omega) (indices k) (rtime k) p z := by
  let j := k-2*r
  let l := indices k
  let t := rtime k
  have hl : l < s.grid.k := d.level_open hk
  have hu : t ∈ s.grid.arc l := (s.scheduled d.fit d.small hk).arc
  unfold sweepLength at hn
  have hj : j+2*r = k := by unfold j;omega
  have hj' : j ≤ endIndex := by omega
  have hn' : 2*n*r ≤ j := by omega
  let pick := fun a : Fin (2*n+1) => j-a.val*r
  have hp (a) : pick a ≤ j := Nat.sub_le _ _
  have hs (a : Fin (2*n+1)) : j ≤ pick a+2*n*r := by
    have hh := Nat.mul_le_mul_right r (show a.val ≤ 2*n from Nat.le_of_lt_succ a.isLt)
    unfold pick
    omega
  have he (a) : pick a ≤ endIndex := (hp a).trans hj'
  have he' : Real.exp t ≤ Real.sqrt (s.grid.t (l+1)) := by
    have hw := hu.2
    have hh : time (-t) ≤ time (-(s.grid.logPoint (l+1))) := by
      rw [time,time,neg_neg,neg_neg]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hw) 2
    rw [s.grid.logPoint_time,min_eq_left hl,time,neg_neg] at hh
    exact (Real.le_sqrt (Real.exp_pos _).le (s.grid.pos _).le).mpr hh
  have hf (a b : Fin (2*n+1)) (hab : a < b) : A^2*rad (pick b)^2 ≤ rad (pick a)^2 := by
    have hm := Nat.mul_le_mul_right r (show a.val+1 ≤ b.val from hab)
    have hk' := Nat.mul_le_mul_right r (show b.val ≤ 2*n from Nat.le_of_lt_succ b.isLt)
    rw [Nat.succ_mul] at hm
    exact d.fit.stride hN hr (by unfold pick;omega) (he a)
  have hd (a g) (ha : indices (pick a) ≤ g) (hg : g < l) :
      rad (pick a)^2 ≤ s.grid.t (g+1) := by
    have hw := (s.scheduled d.fit d.small (he a)).arc.2.trans
      (s.grid.logPoint_mono (Nat.succ_le_succ ha))
    have hh : time (-(rtime (pick a))) ≤ time (-(s.grid.logPoint (g+1))) := by
      rw [time,time,neg_neg,neg_neg]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hw) 2
    rw [s.grid.logPoint_time,min_eq_left (show g+1 ≤ s.grid.k by omega),time,neg_neg,
      Real.exp_log (d.fit.pos (he a))] at hh
    exact hh
  obtain ⟨a,ha⟩ := (h₀).choose_earlier hl le_rfl he' p
    (fun a => indices (pick a)) (fun a => rad (pick a)^2)
    (fun a => sq_pos_of_pos (d.fit.pos (he a))) hf
    (fun a => d.sweep_face h hk ((hp a).trans (by omega))
      (show k ≤ pick a+sweepLength n r by unfold sweepLength; have := hs a;omega)) hd hz
  have ha' := hp a
  have ha'' := hs a
  refine ⟨pick a,by omega,by unfold sweepLength; omega,?_⟩
  rw [absent,d.site_time]
  exact ha


end Board
end Gauge
end Critical.Shield.Method.Vary
