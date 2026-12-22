import Critical.TransitHeatLast

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatPartialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Room

variable (h : s.Room w) {i : ℕ} {y : ℝ} (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (hi : i < j) (z : ℕ → Ω)
local notation "c₀" => h.contact hj.le hy
local notation "d₀" => h.faceContact (hi.trans hj)
local notation "t₀" => Contact.S (h.contact hj.le hy)
local notation "t₁" => s.grid.t (i+1)
local notation "γ" => 10*q.setup.δ
local notation "w₈" => Shot.Backheat.double_pos (s.grid.pos (i+1))
local notation "w₁₆" => Shot.warm_pos (s.grid.pos (i+1))


theorem shot_before : s.grid.t j ≤ t₀ := (s.grid.onArc hj.le hy).before

theorem shot_after : t₀ ≤ s.grid.t (j+1) := by
  have hh : RealAxis.HeatSymbol.time (-y) ≤ RealAxis.HeatSymbol.time (-s.grid.logPoint (j+1)) := by
    rw [RealAxis.HeatSymbol.time,RealAxis.HeatSymbol.time,neg_neg,neg_neg]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hy.2) _
  rw [Mesh.logPoint_time,min_eq_left hj] at hh
  exact hh

include hi in
theorem shot_order : t₁ ≤ t₀ :=
  (s.grid.increasing hi hj.le).trans (h.shot_before hj hy)

theorem shot_unit : t₀ ≤ 1 := (h.shot_after hj hy).trans (s.grid.unit _ hj)

include hj in
theorem shot_step : s.grid.t (j+1) ≤ 2*s.grid.t j :=
  (s.grid.step j hj).2.trans (mul_le_mul_of_nonneg_right
    (by linarith only [q.setup.step,q.setup.small]) (s.grid.pos _).le)

theorem shot_radius : Real.sqrt t₀ ≤ 2*Real.sqrt (s.grid.t j) := by
  apply Real.sqrt_le_iff.mpr
  rw [mul_pow,Real.sq_sqrt (s.grid.pos _).le]
  exact ⟨by positivity,by linarith only [h.shot_after hj hy,shot_step hj,s.grid.pos j]⟩

theorem shot_ritz {f : UnitTorusL2} {R ε : ℝ} {x : UnitTorus} (he : 0 ≤ ε)
    (hr : Local.Ritz h.symbol (h.layer j z) t₀ ε (testing R x) Set.univ f) :
    ∃ u : UnitTorusDomain, Screen.Supported u (testing R x) ∧
      ‖(c₀).G z f - (u:UnitTorusL2)‖ ≤ t₀*Real.sqrt (ε/γ) := by
  have hδ : 0 < γ := mul_pos (by norm_num) q.setup.pos
  have hs : ∀ u v : UnitTorusDomain,
      ⟪h.layer j z u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),h.layer j z v⟫_ℂ :=
    (h.stage j).symmetric (restore W z)
  obtain ⟨u,hu,hu'⟩ := hr.approx (c₀).positive hδ he (h.arc_gap hj hy z) hs
    (h.arc_solve hj hy z f)
  rw [lift_eq] at hu'
  exact ⟨u,hu,hu'⟩

def edgeLoss (R D κ ε F J : ℝ) :=
  let Z := t₀ * Real.sqrt (ε/γ)
  J + (‖increment (c₀) (d₀) z‖ * Z +
    (corrLoss D κ R (Real.sqrt t₀) + corrLoss D κ R (Real.sqrt t₁))*(F+Z))

theorem edge_close {R D κ ε F J : ℝ} {x : UnitTorus}
    (hc : HeatControl D κ) (hd : 0 ≤ D)
    (hp : 2*Real.pi*Real.sqrt t₀ ≤ 1)
    (hR : Real.sqrt t₀ ≤ R) {f : UnitTorusL2}
    (he : 0 ≤ ε) (hf : CloseTo x (4*R) J f)
    (hr : Local.Ritz h.symbol (h.layer j z) t₀ ε (testing R x) Set.univ f)
    (hg : ‖(c₀).G z f‖ ≤ F) :
    CloseTo x (4*R) (h.edgeLoss hj hy hi z R D κ ε F J) (returned (c₀) (d₀) z f) := by
  obtain ⟨u,hu,hu'⟩ := h.shot_ritz hj hy z he hr
  let Z := t₀ * Real.sqrt (ε/γ)
  have he' : ‖(c₀).G z f - (u:UnitTorusL2)‖ ≤ Z := hu'
  have hu₀ : ‖(u:UnitTorusL2)‖ ≤ F+Z := by
    have hh := (norm_add_le _ _).trans (add_le_add hg ((norm_sub_rev _ _).le.trans he'))
    rwa [add_sub_cancel] at hh
  have hu₁ : Confined x R (u:UnitTorusL2) := by
    filter_upwards [hu] with y hy
    intro hy'
    exact hy (fun hdist => (not_le.mpr hy') hdist)
  have h₀ := (Real.sqrt_pos.mpr (c₀).positive).trans_le hR
  have h₁ := Real.sqrt_le_sqrt (h.shot_order hj hy hi)
  have ht := Real.sqrt_le_one.mpr (h.shot_unit hj hy)
  have h₃ := hc h.cube (Real.sqrt_pos.mpr (c₀).positive) ht hp h₀ hu₁
  have h₄ := hc h.cube (Real.sqrt_pos.mpr (s.grid.pos _)) (h₁.trans ht)
    ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans hp) h₀ hu₁
  rw [Real.sq_sqrt (c₀).positive.le] at h₃
  rw [Real.sq_sqrt (s.grid.pos _).le] at h₄
  have hh := h₃.sub h₄
  have hs' := patch_support h z hi.le hj hu₁
  rw [h.potential,h.potential] at hs'
  have hs : Real.sqrt (s.grid.t (j+1)) ≤ 2*R := by
    have hh := (Real.sqrt_le_sqrt (h.shot_before hj hy)).trans hR
    have hu := Real.sqrt_le_sqrt (shot_step hj)
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at hu
    exact hu.trans (mul_le_mul (Real.sqrt_le_iff.mpr (by norm_num)) hh
      (Real.sqrt_nonneg _) (by norm_num))
  have hk : CloseTo x (4*R)
      ((corrLoss D κ R (Real.sqrt t₀)+corrLoss D κ R (Real.sqrt t₁))*(F+Z))
      (increment (c₀) (d₀) z (u:UnitTorusL2)) := by
    let V := (c₀).b.V z - (d₀).b.V z
    have hm : CloseTo x (4*R) 0 (V (u:UnitTorusL2)) :=
      ⟨V (u:UnitTorusL2),hs'.mono (by linarith only [hs,h₀]),by rw [sub_self,norm_zero]⟩
    rw [increment,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply ((c₀).a.L _),
      ← (c₀).corr_eq,← (d₀).corr_eq,h.face_time (hi.trans hj)]
    refine (hm.add hh).mono le_rfl ?_
    rw [zero_add,← add_mul]
    exact mul_le_mul_of_nonneg_left hu₀ (by unfold corrLoss; positivity)
  exact hf.sub (hk.nearby he' le_rfl)

end Room

end Gauge
end Critical.Shield.Method.Vary
