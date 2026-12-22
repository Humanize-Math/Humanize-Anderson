import PaperAlignment.EarlierStartAmount

/-! Full physical separation for the initial row including all insertions. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)




open Shot Rings
local notation "r" => Real.exp y
local notation "j₀" => s.grid.firstFace y
local notation "H₀" => UnitTorusL2
local notation "a₀" => d.point e
variable {u H : ℝ} {a : PulseInitial q}



theorem earlier_start_near_bound
    (hg : ‖w.2.1.2.1‖ ≤ 1) (hp : RateProbes s K)
    (hu : (a₀).S ≤ 1) (hS : (a₀).S ≤ A^i*s.startTime) (hr : (1+allGain m K)^(j₀) ≤ A^j)
    (X : TangentV) (hX : ‖forward (r₀) w.2.1.2.1 X‖ ≤ H) (p : PT)
    (hn : 0 < n) (hy : Bound ν₀ n (h₀).width (A^5/s.startTime)) :
    Bound ((ν₀).restrict ((h₀).safe (j₀))) n
      (d.rowEntry (Nat.zero_le (endIndex)) X e.bound e.arc p)
      (4*Reading.report_bound.choose*H*bareCost q A i j) := by
  have hc := Reading.report_bound.choose_spec.1
  have hH := (norm_nonneg _).trans hX
  have hm := d.start_moment hn hy i j
  have hf := hm.norm.scale (4*Reading.report_bound.choose*H)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 4*Reading.report_bound.choose*H)] at hf
  refine (hf.mono_measure Measure.restrict_le_self).major
    (d.rowEntry_measured (Nat.zero_le (endIndex)) X e.bound e.arc p) ?_
  filter_upwards [ae_restrict_mem ((h₀).safe_meas e.bound),
    ae_restrict_of_ae (d.bare_entries e hg hp hu hS hr X)] with z hz hv
  rw [rowEntry,d.runningRow_block,smul_eq_mul,Real.norm_of_nonneg (by positivity)]
  let V := forward (r₀) w.2.1.2.1 X
  have hV : shortSize s V ≤ 4*H := (short_basic s V).trans
    (mul_le_mul_of_nonneg_left hX (by norm_num))
  refine (hv hz p).trans ((mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self _)
    hV (shortSize_nn s V) (abs_nonneg _)) hc).trans_eq ?_)
  simp only [Real.norm_eq_abs]
  ring

theorem earlier_start_bound (a : PulseInitial q) (hs : Alarm.Thermal.Slender y)
    (hj : (j₀) < s.grid.k) (hS : (a₀).S ≤ A^i*s.startTime)
    (p : PT) (hu : 0 ≤ u) (hd : u*r ≤ dist p.1 p.2)
    (X : TangentV) (hX : ‖forward (r₀) w.2.1.2.1 X‖ ≤ H)
    (hg : ‖w.2.1.2.1‖ ≤ 1) (hp : RateProbes s K)
    (hr : (1+allGain m K)^(j₀) ≤ A^j)
    (hn : 0 < n) (hy : Bound ν₀ n (h₀).width (A^5/s.startTime)) :
    Bound ((ν₀).restrict ((h₀).safe (j₀))) n
      (d.rowEntry (Nat.zero_le (endIndex)) X e.bound e.arc p)
      (earlierStartCost a A i j*earlierStartFactor a u*H) := by
  have ha := s.pos
  have hb := q.setup.bound
  have h₁ : (a₀).S ≤ 1 := by rw [d.point_time]; exact pow_le_one₀ (Real.exp_pos _).le hs.1
  have hx := d.earlier_start_near_bound e hg hp h₁ hS hr X hX p hn hy
  rcases ((norm_nonneg _).trans hX).eq_or_lt with hH | hH
  · rw [←hH] at hx ⊢
    simpa only [mul_zero,zero_mul] using hx
  rcases le_total u (max 20000000 a.C) with h | h
  · exact hx.mono (earlier_start_cost_small ha a h hH.le i j)
  let L₀ := earlierStartL a A i
  have hl : q.setup.potential*A^i ≤ L₀ := le_add_of_nonneg_left (by positivity)
  have hc : a.C ≤ L₀ := by
    unfold L₀ earlierStartL
    linarith only [le_abs_self a.C, show 0 ≤ q.setup.potential*A^i by positivity]
  have hl' : 1 ≤ L₀ := by
    unfold L₀ earlierStartL
    linarith only [abs_nonneg a.C, show 0 ≤ q.setup.potential*A^i by positivity]
  exact (d.earlier_start_far_bound e a hs hj hS hl hc hl' (max_le_iff.mp h).1 (max_le_iff.mp h).2
    p hd X hH hX hg hp hr hn hy).mono (earlier_start_cost_large ha a hu hH.le i j)

end Board
end Gauge
end Critical.Shield.Method.Vary