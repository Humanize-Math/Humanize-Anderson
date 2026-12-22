import Critical.TransitFrozenBase
import Critical.TransitHeatPartial
import Critical.TransitEndDecay
import Critical.TransitHeatReading

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenPartialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable (h : s.Room w) {y : ℝ} (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
local notation "c₀" => h.frozenContact hj.le hy

theorem frozen_arc_gap (z : ℕ → Ω) :
    Screen.Lower h.symbol (Screen.form (h.frozenLayer j z)) (c₀).S (10*q.setup.δ) :=
  h.frozen_lower hj.le (restore W z) _ (s.grid.onArc hj.le hy).before (s.grid.onArc hj.le hy).after

theorem frozen_arc_solve (z : ℕ → Ω) (f : UnitTorusL2) :
    Local.op h.symbol (h.frozenLayer j z) (c₀).S (lift (c₀) z f) = f := by
  change Local.op (c₀).a ((c₀).b.A z) (c₀).S (lift (c₀) z f) = f
  rw [Local.op,(c₀).corr_eq]
  exact ((c₀).inverse z).apply_inverse f

local notation "t₀" => Contact.S (h.frozenContact hj.le hy)
local notation "γ" => 10*q.setup.δ
variable (z : ℕ → Ω)

theorem frozen_shot_ritz {f : UnitTorusL2} {R ε : ℝ} {x : UnitTorus} (he : 0 ≤ ε)
    (hr : Local.Ritz h.symbol (h.frozenLayer j z) t₀ ε (testing R x) Set.univ f) :
    ∃ u : UnitTorusDomain, Screen.Supported u (testing R x) ∧
      ‖(c₀).G z f - (u:UnitTorusL2)‖ ≤ t₀*Real.sqrt (ε/γ) := by
  have hδ : 0 < γ := mul_pos (by norm_num) q.setup.pos
  have hs : ∀ u v : UnitTorusDomain,
      ⟪h.frozenLayer j z u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),h.frozenLayer j z v⟫_ℂ :=
    (h.frozenStage j).symmetric (restore W z)
  obtain ⟨u,hu,hu'⟩ := hr.approx (c₀).positive hδ he (h.frozen_arc_gap hj hy z) hs
    (h.frozen_arc_solve hj hy z f)
  rw [lift_eq] at hu'
  exact ⟨u,hu,hu'⟩

end Room

/-- Uniform Ritz approximation for the two physical heat-vector tests
at every point of a partially traversed last step. -/
theorem frozen_pulse_ritz (q : Plan β) {b : ℝ} (hb : 0 < b) (hw : PulseWeight b K) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
    ∀ {m : Method q.setup} {A : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
      let a := h.frozenContact hj.le hy
      a.S ≤ 1 → 2*Real.pi*Real.sqrt a.S ≤ 1 →
      ∀ (z : ℕ → Ω) (x : UnitTorus) (R : ℝ),
      Local.Ritz h.symbol (h.frozenLayer j z) a.S (C*Real.exp (-d*(R/Real.sqrt a.S)))
        (testing R x) Set.univ (Backheat.pulse a x) := by
  obtain ⟨α,D,hα,hD,hmat⟩ := Decay.matrix_cost
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hD' : 0 ≤ max heatCost D := hD.trans (le_max_right _ _)
  obtain ⟨C,d,hC,hd',hritz⟩ := Decay.ritz_uniform hd hD' hb hα K
  refine ⟨C,d,hC,hd',?_⟩
  intro m A s w h j hj y hy a hs hπ z x R
  let r := Real.sqrt a.S
  have hr : 0 < r := Real.sqrt_pos.mpr a.positive
  have hu : r ≤ 1 := Real.sqrt_le_one.mpr hs
  have ht : r^2 = a.S := Real.sq_sqrt a.positive.le
  have hp := hw a.positive hs (warm_pos a.positive)
    (by linarith only [a.positive]) le_rfl x
  obtain ⟨H,hH,hH'⟩ := (isCompact_univ (X := UnitTorus)).isBounded.subset_closedBall_lt R x
  have htop : testing H x = Set.univ := Set.eq_univ_of_univ_subset hH'
  have hv : Decay.Prepared ((h.frozenStage j).V (restore W z)) r (max heatCost D) :=
    Decay.Prepared.mono (h.frozen_decay hj z hr ((s.grid.onArc hj.le hy).before.trans_eq ht.symm))
      (le_max_left _ D)
  have ha : Decay.KernelCost h.symbol r α (max heatCost D) := by
    intro ψ κ hψ hκ
    exact (hmat h.cube hr hu hπ hψ hκ).mono
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
  have hg : Screen.Lower h.symbol (Screen.form ((h.frozenStage j).A (restore W z))) (r^2)
      (10*q.setup.δ) := by rw [ht]; exact h.frozen_arc_gap hj hy z
  have hh := hritz hr hu (h.frozenStage j) (restore W z) h.cube (h.frozen_stage_principal j)
    hv h.symbol ha hg x (Backheat.pulse a x) hp R H
  rw [ht,htop,min_eq_left hH.le] at hh
  exact hh

end Gauge
end Critical.Shield.Method.Vary
