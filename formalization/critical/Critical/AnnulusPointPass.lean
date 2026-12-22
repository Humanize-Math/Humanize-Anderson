import Critical.AnnulusPointResidue

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPointPassFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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


def centeredPrice (X : TangentV) (j : ℕ) (g H : ℝ) :=
  (N^θ)^(1/8:ℝ)*((N^θ)⁻¹*(load₀).D j X + |(load₀).b j X|/g) +
    N^(1/5000:ℝ)*N^(-1/8:ℝ)*H/2

/-- Only the centered propagation is charged here. The actual uncentered
Fourier projection is bounded separately, with no stationarity hypothesis. -/
structure PointPass (X : TangentV) (j : ℕ) (g H C : ℝ) : Prop where
  constant : Reading.charge ≤ C
  small : Reading.charge * g ≤ N^(-1/8:ℝ)/2
  centered : ∀ (hj : j < endIndex) (x : UnitTorus × UnitTorus),
    eLpNorm (d.residue hj X x) 128 (d.pointLaw (j+1)) ≤ ENNReal.ofReal (d.centeredPrice X j g H)

variable {d}

theorem point_small :
    ∀ᶠ N in atTop, ∀ {g : ℝ}, g ≤ N^(-1/4:ℝ) → Reading.charge*g ≤ N^(-1/8:ℝ)/2 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).eventually
      (eventually_ge_atTop (2*Reading.charge))] with N hn hb g hg
  refine (mul_le_mul_of_nonneg_left hg Reading.charge_nn).trans ?_
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_right_comm,mul_comm _ (2:ℝ)]
  refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ N^(-1/4:ℝ))).trans_eq ?_
  rw [← Real.rpow_add hn]
  norm_num

theorem PointPass.propagate (h : d.PointPass X j g H C) (hj : j < endIndex)
    (hr : Regime C N θ) (hg : 0 < g) (hq : g^2*N ≤ 64) (hh : 0 ≤ H)
    (hm : d.MeanPass X j g H) :
    let b := (hr.geometry d.fit hg hq).budget hr.ready
    let T := d.physicalReadings
    T.D (j+1) X ≤ b.R*(b.b*T.D j X + |T.b j X|/b.g) +
      b.C*(|T.m (j+1) X|+‖T.z (j+1) X‖+b.d j*T.F j X) + b.a*b.ζ*H := by
  intro b T
  have hn := zero_lt_one.trans_le hr.ready.large
  have hD : 0 ≤ T.D j X := (d.reading_nonnegative X j hj.le).1
  have hF : 0 ≤ T.F j X := (d.reading_nonnegative X j hj.le).2.2
  have he : T.F (j+1) X ≤ b.d j*T.F j X + b.a*b.g*H := by
    have hc := d.valid_mean X j hj.le
    unfold validMean at hc
    have ht := hc.transport (sq_pos_of_pos (d.fit.pos hj.le))
      (sq_pos_of_pos (d.fit.pos hj)) (d.thermal_step hr hj) hm.fourth
    rw [← div_pow,← inv_div,inv_pow] at ht
    unfold T
    rw [d.reading_fourth,d.reading_fourth,Fourth.Thermal.cut_succ]
    exact ht
  have hz : 0 ≤ d.centeredPrice X j g H := by
    unfold centeredPrice
    unfold T at hD
    positivity
  have hc := d.charge_residue hj X hz (h.centered hj)
  have he' : d.meanBill X (j+1) ≤
      |T.m (j+1) X|+‖T.z (j+1) X‖+b.d j*T.F j X + b.a*b.g*H :=
    (add_le_add le_rfl he).trans_eq (add_assoc _ _ _).symm
  have hx : Reading.charge * b.g ≤ b.ζ / 2 := h.small
  have hu : Reading.charge * d.meanBill X (j+1) ≤
      b.C*(|T.m (j+1) X|+‖T.z (j+1) X‖+b.d j*T.F j X) + b.a*b.ζ*H/2 := by
    refine (mul_le_mul_of_nonneg_left he' Reading.charge_nn).trans ?_
    rw [mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right h.constant
      (add_nonneg (by positivity) (mul_nonneg (b.scale j hj).1 hF))) ?_
    exact (le_of_eq (by ring : Reading.charge * (b.a*b.g*H) = Reading.charge*b.g*(b.a*H))).trans
      ((mul_le_mul_of_nonneg_right hx (mul_nonneg b.factor hh)).trans_eq (by ring))
  refine hc.trans ((add_le_add le_rfl hu).trans_eq ?_)
  change b.R*(b.b*T.D j X + |T.b j X|/b.g) + b.a*b.ζ*H/2 + _ = _
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary


