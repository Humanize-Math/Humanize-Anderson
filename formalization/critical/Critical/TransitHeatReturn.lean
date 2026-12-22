import Critical.TransitHeatInsert
import Critical.TransitHeatCorr
import Critical.TransitHeatBoost

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatReturnInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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

def HeatControl (B γ : ℝ) : Prop :=
  ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
    {r : ℝ}, 0 < r → r ≤ 1 → 2*Real.pi*r ≤ 1 → ∀ {x : UnitTorus} {R : ℝ}, 0 < R →
    ∀ {u : UnitTorusL2}, Confined x R u →
      CloseTo x (4*R) (corrLoss B γ R r * ‖u‖) (Screen.corr (matrixHeat G hG) (r^2) u)

theorem heat_control_exists : ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ HeatControl B γ := corr_close

namespace Room

variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < s.grid.k)
    (z : ℕ → Ω) {x : UnitTorus} {R D κ ε F J : ℝ}
local notation "c₀" => h.faceContact hj
local notation "d₀" => h.faceContact hi
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)
local notation "γ" => 10*q.setup.δ

private theorem accurate (hc : HeatControl D κ)
    (ht : Real.sqrt t₀ ≤ 1) (hp : 2*Real.pi*Real.sqrt t₀ ≤ 1)
    (hR : 0 < R) {u : UnitTorusL2} (hu : Confined x R u) :
    CloseTo x (4*R) (corrLoss D κ R (Real.sqrt t₀) * ‖u‖) ((c₀).a.L (c₀).s u) := by
  have hh := hc h.cube (Real.sqrt_pos.mpr (s.grid.pos _)) ht hp hR hu
  rw [Real.sq_sqrt (s.grid.pos _).le] at hh
  rw [← (c₀).corr_eq,h.face_time hj]
  exact hh

def returnLoss (R D κ ε F J : ℝ) :=
  let Z := t₀ * Real.sqrt (ε/γ)
  J + (‖increment (c₀) (d₀) z‖ * Z +
    (corrLoss D κ R (Real.sqrt t₀) + corrLoss D κ R (Real.sqrt t₁))*(F+Z))

/-- The restarted vector has a compact approximation even though the two
reference resolvents in the comparison have different smoothing times. -/
theorem returned_close (hc : HeatControl D κ) (hd : 0 ≤ D)
    (ht : Real.sqrt t₀ ≤ 1) (hp : 2*Real.pi*Real.sqrt t₀ ≤ 1)
    (hij : i ≤ j) (hR : Real.sqrt t₀ ≤ R) {f : UnitTorusL2}
    (he : 0 ≤ ε) (hf : CloseTo x (4*R) J f)
    (hr : Local.Ritz h.symbol (h.layer j z) t₀ ε (testing R x) Set.univ f)
    (hg : ‖(c₀).G z f‖ ≤ F) :
    CloseTo x (4*R) (h.returnLoss hj hi z R D κ ε F J) (returned (c₀) (d₀) z f) := by
  have hδ : 0 < γ := mul_pos (by norm_num) q.setup.pos
  have hs : ∀ u v : UnitTorusDomain,
      ⟪h.layer j z u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),h.layer j z v⟫_ℂ :=
    (h.stage j).symmetric (restore W z)
  obtain ⟨u,hu,hu'⟩ := hr.approx (s.grid.pos _) hδ he (h.gap hj z) hs (h.face_solve hj z f)
  let Z := t₀ * Real.sqrt (ε/γ)
  have he' : ‖(c₀).G z f - (u:UnitTorusL2)‖ ≤ Z := hu'
  have hu₀ : ‖(u:UnitTorusL2)‖ ≤ F+Z := by
    have hh := (norm_add_le _ _).trans (add_le_add hg ((norm_sub_rev _ _).le.trans he'))
    rwa [add_sub_cancel] at hh
  have hu₁ : Confined x R (u:UnitTorusL2) := by
    filter_upwards [hu] with y hy
    intro hy'
    exact hy (fun hdist => (not_le.mpr hy') hdist)
  have h₀ := (Real.sqrt_pos.mpr (s.grid.pos _)).trans_le hR
  have h₁ := Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ hij) hj)
  have hh := (h.accurate hj hc ht hp h₀ hu₁).sub
    (h.accurate hi hc (h₁.trans ht)
      ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans hp) h₀ hu₁)
  have hs' := patch_support h z hij hj hu₁
  rw [h.potential,h.potential] at hs'
  have hk : CloseTo x (4*R)
      ((corrLoss D κ R (Real.sqrt t₀)+corrLoss D κ R (Real.sqrt t₁))*(F+Z))
      (increment (c₀) (d₀) z (u:UnitTorusL2)) := by
    let V := (c₀).b.V z - (d₀).b.V z
    have hm : CloseTo x (4*R) 0 (V (u:UnitTorusL2)) :=
      ⟨V (u:UnitTorusL2),hs'.mono (by linarith only [hR,h₀]),by rw [sub_self,norm_zero]⟩
    rw [increment,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply ((c₀).a.L _)]
    refine (hm.add hh).mono le_rfl ?_
    rw [zero_add,← add_mul]
    exact mul_le_mul_of_nonneg_left hu₀ (by unfold corrLoss; positivity)
  exact hf.sub (hk.nearby he' le_rfl)

end Room

end Gauge
end Critical.Shield.Method.Vary
