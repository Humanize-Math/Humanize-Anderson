import Critical.OriginMassSlope

/-! No assumption on derivatives of historical insertions enters
the first kinetic column. The sole probabilistic input is the
probability of an active site strictly before the first shot. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originMassRealInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



open TwoLoop TwoLoop.Return TwoLoop.Return.Difference
local notation "I" => Grid 4

theorem project_small {F : I → ℝ}
    (h : ∀ d : I, squareSum (periodicFrequency 1 d) ≤ 128 →
      |2*F 0-F d-F (-d)| ≤ M) :
    ‖Match.project F‖ ≤ M := by
  have he (i j : Fin 4) : |Physical.diff F i j| ≤ M/2 := by
    let d := TwoLoop.Return.Difference.direction i j
    have hu := zero_lt_one.trans_le unit_range.1
    have hs := direction_bound i j
    have hh := h d hs
    change |(F 0-(F d+F (-d))/2)/unit| ≤ M/2
    rw [abs_div,abs_of_pos hu]
    refine (div_le_self (abs_nonneg _) unit_range.1).trans ?_
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hh]
  have hi (i j : Fin 4) : |Physical.matrix F i j| ≤ M := by
    have ha := he i j
    have hb := he i i
    have hc := he j j
    simp only [Physical.matrix,Matrix.of_apply,Critical.Coordinates.extract]
    split
    · linarith only [hb,abs_nonneg (Physical.diff F i i)]
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb,abs_le.mp hc]
  rw [pi_norm_le_iff_of_nonempty]
  intro i
  rw [Real.norm_eq_abs]
  exact hi (Match.indices.symm i).1.1 (Match.indices.symm i).1.2


theorem mass_column (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) {b : ℝ} (hb : 0 < b)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} (s : Gauge W φ m B A) {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ),
    w ∈ Plate β J A → w.2.1.2.1^2*N ≤ 64 →
    hw.self_of_nhds.Activation (s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0)))
      (Real.exp (-b*A)) →
    ∀ e : Bounds, ‖(s.measurements p hu hw e).z 0 (0,1,0,0)‖ ≤ 1/50 := by
  filter_upwards [Room.bill_budget W φ m B hb,Room.lift_small W φ q B J hb,
    Shot.small_radii φ] with N hB hL hS
  intro A θ s w hw p hp hq ha e
  let h := hw.self_of_nhds
  let σ := Tangent.Radii.radius N A θ 0
  let t := Real.log σ
  let j := s.grid.firstFace t
  let r : s.Shot t := s.scheduled p hu (Nat.zero_le _)
  let a := h.contact r.bound r.arc
  have hs : 0 < σ := p.pos (Nat.zero_le _)
  have ht : a.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hs]
  have hj : j < s.grid.k := Shot.initial_index p hu s
  obtain ⟨hl,hm,hi⟩ := hS p
  have hi' : h.data.i.ε*φ.radius < 1/2 := by
    have hl := (Plate.limits hp ((zero_lt_one.trans p.positive).le.trans p.low)).1
    rw [Room.data,record_scale]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hl))
      φ.radius_nonneg).trans_lt hi
  have hc := hB h p j hj ((s.grid.onArc hj.le r.arc).before.trans_eq ht) ha
  have hd := hL h hp p hq j hj.le
  rw [s.measure_matrix p hu hw e (Nat.zero_le _)]
  refine project_small fun k hk => ?_
  have h₀ := r.scalar_bound h hw σ hj (Real.exp_pos _).le ha hi' k hk
    (h.totalBill_int σ j) (h.totalBill_nn σ j)
    (r.bill_estimate h hw hj hs hl hm ht k hk)
  refine h₀.trans ?_
  dsimp only
  rw [ht]
  exact (add_le_add hd hc).trans_eq (by norm_num)

end Gauge
end Critical.Shield.Method.Vary
