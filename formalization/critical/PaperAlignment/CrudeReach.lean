import PaperAlignment.CrudeAperture
import PaperAlignment.CrudeCellsInput
import Critical.MeterSensorSignals
import Critical.TangentSlotNearEarlyReach

/-! Separation of the physical smoothed entries at all interior radii. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeReachFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot

theorem reach_row (hk : k ≤ endIndex) (X : TangentV) (hj : j < s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe j → Room.Reach s j
      ((h₀).tangentJet j z (forward (r₀) w.2.1.2.1 X) - d.U hk X j z) := by
  filter_upwards [d.supplied_reach d.sensor_signals hk X hj] with z hz hs
  have he (c : ℝ) (T : Op) : (c:ℂ) • T = c • T := by
    refine ContinuousLinearMap.ext fun f => ?_
    simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
  have hh : Room.Reach s j (d.supplied X hk j z) := hz hs
  unfold supplied Room.correctedJet at hh
  rw [he] at hh
  exact @hh

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem separation_size (s : Gauge W φ m B A)
    (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j) :
    Real.sqrt (s.grid.t (j+1)) ≤ 2*Real.exp t := by
  have hw := (s.grid.onArc hj.le ht).before
  change s.grid.t j ≤ RealAxis.HeatSymbol.time (-t) at hw
  rw [RealAxis.HeatSymbol.time,neg_neg] at hw
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (s.grid.step _ hj).2.trans ?_⟩
  rw [mul_pow]
  exact mul_le_mul (by linarith only [q.setup.step,q.setup.small]) hw (s.grid.pos _).le (by norm_num)

theorem distant_row (hk : k ≤ endIndex) (hj : j < s.grid.k)
    (ht : t ∈ s.grid.arc j) (x : PT) (h : d.Higher X p H c) (hp : p ≠ 0)
    {r E L : ℝ} (hh : SlotSize ((h₀).contact hj.le ht) r L E)
    (hr : Real.exp t ≤ r) (hd : 32769*r < dist x.1 x.2)
    (hH : 0 < H) :
    Capped ((ν₀).restrict ((h₀).safe j)) p (d.rowEntry hk X hj.le ht x)
      (4096*L^11*Real.sqrt E*(4*(Real.exp (c*A)*H))) := by
  let V := forward (r₀) w.2.1.2.1 X
  let T := fun z => (h₀).tangentJet j z V - d.U hk X j z
  let R := Real.exp (c*A)*H
  have hR : 0 < R := mul_pos (Real.exp_pos _) hH
  have hv : ‖kinetic V.2.1‖ ≤ R := (norm_snd_le V.2.1.2).trans
    ((norm_snd_le V.2.1).trans ((norm_fst_le V.2).trans ((norm_snd_le V).trans h.1)))
  have hb : Capped ν₀ p (fun _ => R+‖kinetic V.2.1‖) (R+R) := by
    refine (Bound.constant ?_).capped
    rw [Real.norm_of_nonneg (by positivity)]
    exact add_le_add le_rfl hv
  have hu : Capped ν₀ p T (R+R) := (h.2.1 j hj.le).sub (h.2.2 hk j hj.le) hp
  have hu' : Capped ν₀ p (fun z => ‖T z‖) (R+R) :=
    hu.major (.of_forall fun _ => (Real.norm_of_nonneg (norm_nonneg _)).le)
  have hc : Capped ν₀ p (fun z => R+‖kinetic V.2.1‖+‖T z‖) (4*R) :=
    (hb.add hu' hp).mono (by linarith)
  have hr' := hh.large
  have hz := (ae_restrict_iff' ((h₀).safe_meas hj.le)).mpr (d.reach_row hk X hj)
  refine (hc.mono_measure Measure.restrict_le_self).weighted (by positivity) ?_
  filter_upwards [hz] with z hT
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R+‖kinetic V.2.1‖+‖T z‖)]
  refine hh.report_west V.2.1 (T z) hR hd ?_
  intro u v hu hv
  rw [←inner_conj_symm]
  have he : r+Real.sqrt (s.grid.t (j+1))+r < dist x.2 x.1 := by
    rw [dist_comm]
    linarith only [hd,hr,hh.pos,separation_size s hj ht]
  rw [hT hv hu he,map_zero]

end Board
end Gauge
end Critical.Shield.Method.Vary
