import Critical.TransitMomentStable
import Critical.SpatialTop

import Critical.AlarmAgreement

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcRitzStageInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 135000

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


open Shot Shot.Backheat

namespace Room

variable (h : s.Room w) {i : ℕ} {y : ℝ} (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (hi : i < j) (z : ℕ → Ω)
local notation "c₀" => h.contact hj.le hy
local notation "d₀" => h.faceContact (hi.trans hj)
local notation "t₀" => Contact.S (h.contact hj.le hy)
local notation "t₁" => s.grid.t (i+1)
local notation "γ" => β/2
local notation "w₈" => Shot.Backheat.double_pos (s.grid.pos (i+1))
local notation "w₁₆" => Shot.warm_pos (s.grid.pos (i+1))


theorem fixed_operator :
    Local.op Screen.iso (h.layer j z) t₀ = (c₀).fixedOp z := by
  change Local.op Screen.iso ((c₀).b.A z) (c₀).S = (c₀).fixedOp z
  rw [Local.op,(c₀).corr_eq]
  rfl

theorem fixed_stage_gap :
    Screen.Lower Screen.iso (Screen.form (h.layer j z)) t₀ γ := by
  intro u
  rw [Alarm.level_eq,Screen.mass,h.fixed_operator hj hy z]
  exact (c₀).fixed_lower h.near q.short z u

def fixedStage : Stage Screen.iso (h.layer j z) t₀ γ where
  pos := (c₀).positive
  lower := h.fixed_stage_gap hj hy z
  symm := (h.stage j).symmetric (restore W z)
  R := (c₀).fixedG z
  eqn := by
    rw [h.fixed_operator hj hy z]
    exact ((c₀).fixed_spec h.near q.short z).1

private theorem stage_approx {f : UnitTorusL2} {t R δ ε : ℝ} {x : UnitTorus}
    {H : Hamiltonian} (d : Stage Screen.iso H t δ)
    (hd : 0 < δ) (he : 0 ≤ ε)
    (hr : Local.Ritz Screen.iso H t ε (testing R x) Set.univ f) :
    ∃ u : UnitTorusDomain, Screen.Supported u (testing R x) ∧
      ‖d.R f - (u:UnitTorusL2)‖ ≤ t*Real.sqrt (ε/δ) := by
  let v : UnitTorusDomain := ⟨d.R f,d.eqn.inDomain f⟩
  have hv : Local.op Screen.iso H t v = f := d.eqn.apply_inverse f
  exact hr.approx (v:=v) d.pos hd he d.lower d.symm hv

theorem fixed_ritz_close {f : UnitTorusL2} {R ε : ℝ} {x : UnitTorus} (he : 0 ≤ ε)
    (hr : Local.Ritz Screen.iso (h.layer j z) t₀ ε (testing R x) Set.univ f) :
    ∃ u : UnitTorusDomain, Screen.Supported u (testing R x) ∧
      ‖(c₀).fixedG z f - (u:UnitTorusL2)‖ ≤ t₀*Real.sqrt (ε/(β/2)) := by
  let d := h.fixedStage hj hy z
  exact stage_approx d (half_pos q.beta) he hr

end Room
end Gauge
end Critical.Shield.Method.Vary
