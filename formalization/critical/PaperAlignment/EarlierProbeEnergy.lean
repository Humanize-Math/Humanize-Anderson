import PaperAlignment.EarlierSlope
import PaperAlignment.EarlierProbeShell
import Critical.TransitArcJetForm

/-! Graph cost on a true selected column, preserving the microscopic scale. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierProbeEnergyUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2000000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

set_option Elab.async false
variable {hj : j < s.grid.k} {F ρ : ℝ}


variable {z' : ℕ → Ω} {U E : ℝ}


variable {L Y : ℝ}


variable {G : ℝ}



def earlierGraph (s : Gauge W φ m B A) (j : ℕ) (K C : ℝ) :=
  8*(K+(q.setup.potential/s.startTime*s.grid.t (j+1)+1)*C)

theorem earlier_probe_energy (hj : j < s.grid.k) (z : ℕ → Ω) (g : H)
    (hg : ‖g‖ ≤ K) (hp : ‖h.selected hj z g‖ ≤ τ*C) (v : State) :
    ‖kineticJet v (Frozen.Reference.vector h hj z h.frozen_above g)‖ ≤
      ‖kinetic v‖ * earlierGraph s j K C := by
  let d := h.frozenStage j
  let u := Frozen.Reference.vector h hj z h.frozen_above g
  let L := Screen.corr (decisionMatrix) τ
  let V := d.V (restore W z)
  have he : d.ref.D u = g - (V (u:H) + L (u:H)) := by
    apply eq_sub_of_add_eq
    rw [←add_assoc]
    have hu := Frozen.Reference.solved h hj z h.frozen_above g
    rw [Local.op_apply] at hu
    exact hu
  have hh : ‖torusFreeGenerator 1 u‖ ≤ 2*‖d.ref.D u‖ := by
    have hu := norm_sub_norm_le (torusFreeGenerator 1 u) (d.ref.D u)
    rw [norm_sub_rev] at hu
    linarith only [hu,d.ref.near u]
  have hb : ‖V‖ ≤ q.setup.potential/s.startTime := h.frozen_bounded hj.le _
  have hl : ‖L‖ ≤ (τ)⁻¹ := by
    unfold L
    rw [← h.frozen_time hj, (h.frozenFace hj).corr_eq]
    unfold RealAxis.HeatSymbol.L
    exact torusFourierMultiplier_norm_le _ _ _
  have ht := s.grid.pos (j+1)
  have hh' : ‖d.ref.D u‖ ≤ K+(q.setup.potential/s.startTime*(τ)+1)*C := by
    rw [he]
    have hv := (V.le_opNorm _).trans (mul_le_mul hb (show ‖(u:H)‖ ≤ τ*C from hp)
      (norm_nonneg _) ((norm_nonneg _).trans hb))
    have hw := (L.le_opNorm _).trans (mul_le_mul hl (show ‖(u:H)‖ ≤ τ*C from hp)
      (norm_nonneg _) (by positivity))
    rw [inv_mul_cancel_left₀ ht.ne'] at hw
    exact (norm_sub_le _ _).trans (add_le_add hg ((norm_add_le _ _).trans
      ((add_le_add hv hw).trans_eq (by ring))))
  exact (kineticJet_bound v u).trans ((mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_left hh' (by norm_num))) (by positivity)).trans_eq
      (by unfold earlierGraph; ring))

end Room
end Gauge
end Critical.Shield.Method.Vary