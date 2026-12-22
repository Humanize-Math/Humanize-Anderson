import Critical.TangentDuoJoint
import Critical.TangentDuoCover
import Critical.TangentThermalPredefect

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoTerminalFieldFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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



variable {h : s.Room w} {D₀ : ℝ}

namespace Room
open Even Cubic.Warm Shot.Thermal
local notation "Op" => UnitTorusOperator
variable {l : ℕ} {a c H γ t : ℝ} {v : Input} {U : (ℕ → Ω) → Op}

/-- Uncut scalar measurement. Its value agrees with the tangent channel
on the safe part of the tape, without discarding the Gaussian derivative. -/
def terminalLive (h : s.Room w) (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l)
    (v : Input) (U : (ℕ → Ω) → Op) (a : ℝ) (p : Ends) (z : ℕ → Ω) :=
  let q := h.contact hl ht;
  -⟪q.G z (Shot.markedSource q p.1),
    (Shot.markedLeg q z v.2.1 (h.correctedJet U a l v z)) (Shot.markedSource q p.2)⟫_ℂ

theorem terminal_live_eq (h : s.Room w) (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l)
    (v : Input) (U : (ℕ → Ω) → Op) (a : ℝ) (p : Ends) (z : ℕ → Ω) (hs : z ∈ h.safe l) :
    (h.adjustedForm U a hl ht v (Cubic.Warm.sample p)).tangent z =
      h.terminalLive hl ht v U a p z :=
  Shot.adjusted_read _ _ _ _ _ _ _ _ _ hs

/-- A common power budget before and after the time of insertion. -/
theorem terminal_field (h : s.Room w) (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l)
    (hr : Board.ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    (hf : h.Port hl ht γ) (p : Ends)
    (hv : ‖v‖ ≤ L)
    (hM : Capped (ν₀) 128 (fun z => h.tangentJet l z v) L)
    (hU : Capped (ν₀) 128 (fun z => a • U z) L) :
    Capped (ν₀) 128 (h.adjustedForm U a hl ht v (Cubic.Warm.sample p)).tangent
      (24*Real.exp A^28*(3*L)) := by
  let r := h.contact hl ht
  have hk : ‖Trajectory.Body.kinetic v.2.1‖ ≤ L :=
    (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
      ((norm_fst_le v.2).trans ((norm_snd_le v).trans hv)))
  have hp := (norm_nonneg _).trans hk
  obtain ⟨Y,hY,hy⟩ := hM
  obtain ⟨Z,hZ,hz⟩ := hU
  have hc : Bound ν₀ 128 (fun z => L+(Y z+Z z)) (3*L) :=
    ((Bound.constant (x:=L) (Real.norm_of_nonneg hp).le).add (hY.add hZ
      (by decide)) (by decide)).mono (by linarith)
  have hh : r.S⁻¹ ≤ Real.exp A^6 := by
    change (RealAxis.HeatSymbol.time (-t))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact (hr.2.2 h hl ht).start
  refine hc.capped.weighted (by positivity) ?_
  filter_upwards [hy,hz] with z hY hZ
  change ‖h.tangentJet l z v‖ ≤ Y z at hY
  change ‖a • U z‖ ≤ Z z at hZ
  by_cases hs : z ∈ h.safe l
  · have hu : ‖r.G z‖ ≤ Real.exp A :=
      (r.solve z).choose_spec.2.trans ((div_le_div_of_nonneg_right
        (h.observation_time hl ht) q.beta.le).trans hβ)
    have he (T : Op) : (a:ℂ) • T = a • T := by
      refine ContinuousLinearMap.ext fun f => ?_
      simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
    have h₁ : ‖Trajectory.Body.kinetic v.2.1‖ + ‖h.correctedJet U a l v z‖ ≤ ‖L+(Y z+Z z)‖ := by
      refine le_trans (add_le_add hk ?_) (le_abs_self _)
      simp only [correctedJet,he]
      exact (norm_sub_le _ _).trans (add_le_add hY hZ)
    have h₂ := (Shot.marked_price r z v.2.1 (h.correctedJet U a l v z)
        (Real.one_le_exp_iff.mpr s.pos.le) hu ((hr.2.2 h hl ht).bare z) hh).trans
      (mul_le_mul_of_nonneg_left h₁ (by positivity))
    rw [h.terminal_live_eq _ _ _ _ _ _ _ hs,terminalLive,norm_neg]
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul (hf.bounded z p.1)
      (((Shot.markedLeg r z v.2.1 (h.correctedJet U a l v z)).le_of_opNorm_le h₂ _).trans
        (mul_le_mul_of_nonneg_left (hf.size p.2) (by positivity))) (norm_nonneg _)
      (by positivity)).trans_eq (by ring))
  have hs' := congrFun (Shot.rejected_mark r (h.observation_time hl ht) (h.safe l)
    (fun z => h.tangentJet l z v) U v.2.1 a p) z
  rw [Pi.sub_apply,Shot.keptMark,Set.indicator_of_not_mem hs,sub_zero,
    Set.indicator_of_mem (Set.mem_compl hs)] at hs'
  unfold adjustedForm
  rw [hs']
  have hu : ‖a • U z‖ ≤ ‖L+(Y z+Z z)‖ :=
    hZ.trans ((le_add_of_nonneg_left ((norm_nonneg _).trans hY)).trans
      ((le_add_of_nonneg_left hp).trans (le_abs_self _)))
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul (hf.bounded z p.1)
    (((a • U z) : Op).le_opNorm _ |>.trans
      (mul_le_mul hu (hf.bounded z p.2) (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)
      (by positivity)).trans ?_)
  rw [show ∀ x : ℝ, Real.exp A^7 * (x * Real.exp A^7) = Real.exp A^14*x by intro x; ring]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (Real.one_le_exp_iff.mpr s.pos.le)
    (by decide : 14 ≤ 28)).trans (le_mul_of_one_le_left (by positivity) (by norm_num))) (norm_nonneg _)

end Room
end Gauge
end Critical.Shield.Method.Vary
