import Critical.TangentThermalRatio
import Critical.TangentThermalSupply

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalReserveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000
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
variable {g H : ℝ}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
local notation "Z" => ℕ → Ω

open Tangent.Even

open Shot.Thermal
local notation "H₀" => UnitTorusL2



local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
open Cubic.Warm

def Allow (X : TangentV) (hj : j+1 < endIndex) (H : ℝ) :=
  ∀ {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
    t ∈ Icc (rtime (j+1)) (rtime (j+2)) →
    ∀ p : PT,
    Capped ((ν₀).restrict ((h₀).safe (level s N θ j))) 128
      (d.stamp (Nat.le_of_lt (Nat.lt_of_succ_lt hj)) X ((h₀).contact hl ht) p)
      (Cubic.Warm.reach N*H/(radiusTime t)^3/16)

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem narrow {t : ℝ} (hN : 800 ≤ N) (hj : j ≤ endIndex)
    (ht : t ≤ rtime j) : Alarm.Thermal.Slender t := by
  have ha := hN.trans d.fit.low
  have he : Real.exp t ≤ Real.exp (-A/100) := by
    refine ((Real.le_log_iff_exp_le (d.fit.pos hj)).mp ht).trans
      ((d.fit.brackets hj).2.trans (Real.exp_le_exp.mpr ?_))
    unfold Tangent.Radii.phase
    exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj)) d.fit.width.le)
  refine ⟨he.trans (Real.exp_le_one_iff.mpr (by linarith)),?_⟩
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*Real.pi)).trans ?_
  rw [neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
  linarith only [ha,Real.pi_le_four,Real.add_one_le_exp (A/100)]

theorem reserve_stamp (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ M C : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
    θ ≤ 1/5000000000 → ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
      (hq : w.2.1.2.1^2*N ≤ 64) (x X : TangentV) {j : ℕ} (hj : j+1 < Tangent.Radii.count N A θ),
        let z := h.geometry d.fit hg hq
        let p := z.budget h.ready
        d.Allow X hj (d.request p z.size x X (j+1)) := by
  obtain ⟨D,hD,h⟩ := stamp_price q.beta
  filter_upwards [reach_cost (K:=D),eventually_ge_atTop (800:ℝ)] with N hu hN
  intro A θ M C w s d hk hr hg hq x X j hj z p l hl t ht he y
  obtain ⟨hv,hy⟩ := d.double_step hr hj he
  have hz := d.narrow hN hj he.2
  have hp := d.one_charge hr hg hq x X (Nat.lt_of_succ_lt hj)
  have hn := Alarm.Mass.pos t
  have hreq : 0 ≤ d.request p z.size x X (j+1) := by
    have hh := hp
    exact nonneg_of_mul_nonneg_right ((d.charge_nn _ X).trans hh)
      (by have : 0 < N := by linarith
          positivity)
  have hi := (d.site (Nat.le_of_lt (Nat.lt_of_succ_lt hj))).positive
  refine (h d _ X hl ht hz hv y).mono ?_
  rw [div_right_comm,mul_div_right_comm (Cubic.Warm.reach N) (d.request p z.size x X (j+1)) (16:ℝ)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (div_nonneg hn.le hi.le) hy 5) hD) hp (d.charge_nn _ X) (by positivity)
  refine hh.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hu hk) hreq

end Board
end Gauge
end Critical.Shield.Method.Vary
