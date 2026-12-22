import Critical.AnnulusEvenSpent
import PaperAlignment.ShapeSolvePhysical

/-! The Ritz envelope is uniform in the mollifier of the observation. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance solveEdgeUniform : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


/-- Uniform Ritz approximation for the two physical heat-vector tests
at every point of a partially traversed last step. -/
theorem shape_pulse_ritz (q : Plan β) {b : ℝ} (hb : 0 < b) (hw : PulseWeight b K) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
    ∀ {φ : UnitTorusMollifier} {m : Method q.setup} {A : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
      let a := h.contact hj.le hy
      a.S ≤ 1 → 2*Real.pi*Real.sqrt a.S ≤ 1 →
      ∀ (z : ℕ → Ω) (x : UnitTorus) (R : ℝ),
      Local.Ritz h.symbol (h.layer j z) a.S (C*Real.exp (-d*(R/Real.sqrt a.S)))
        (testing R x) Set.univ (Backheat.pulse a x) := by
  obtain ⟨α,D,hα,hD,hmat⟩ := Decay.matrix_cost
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hD' : 0 ≤ max heatCost D := hD.trans (le_max_right _ _)
  obtain ⟨C,d,hC,hd',hritz⟩ := Decay.ritz_uniform hd hD' hb hα K
  refine ⟨C,d,hC,hd',?_⟩
  intro φ m A s w h j hj y hy a hs hπ z x R
  let r := Real.sqrt a.S
  have hr : 0 < r := Real.sqrt_pos.mpr a.positive
  have hu : r ≤ 1 := Real.sqrt_le_one.mpr hs
  have ht : r^2 = a.S := Real.sq_sqrt a.positive.le
  have hp := hw a.positive hs (warm_pos a.positive)
    (by linarith only [a.positive]) le_rfl x
  obtain ⟨H,hH,hH'⟩ := (isCompact_univ (X := UnitTorus)).isBounded.subset_closedBall_lt R x
  have htop : testing H x = Set.univ := Set.eq_univ_of_univ_subset hH'
  have hv : Decay.Prepared ((h.stage j).V (restore W z)) r (max heatCost D) :=
    Decay.Prepared.mono (h.face_decay hj z hr ((s.grid.onArc hj.le hy).before.trans_eq ht.symm))
      (le_max_left _ D)
  have ha : Decay.KernelCost h.symbol r α (max heatCost D) := by
    intro ψ κ hψ hκ
    exact (hmat h.cube hr hu hπ hψ hκ).mono
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
  have hg : Screen.Lower h.symbol (Screen.form ((h.stage j).A (restore W z))) (r^2)
      (10*q.setup.δ) := by rw [ht]; exact h.arc_gap hj hy z
  have hh := hritz hr hu (h.stage j) (restore W z) h.cube (h.kinetic_stage j)
    hv h.symbol ha hg x (Backheat.pulse a x) hp R H
  rw [ht,htop,min_eq_left hH.le] at hh
  exact hh

namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem shape_edge_constants (q : Plan β) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
    ∀ {φ : UnitTorusMollifier} {m : Method q.setup} {A : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {k : ℕ} (hk : k < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc k),
      let a := h.contact hk.le hy
      2*Real.pi*Real.sqrt a.S ≤ 1 →
      ∀ (z : ℕ → Ω) (x : UnitTorus) (R : ℝ),
        Edge a z x R (Real.sqrt (C*Real.exp (-d*(R/Real.sqrt a.S))/(10*q.setup.δ))) := by
  obtain ⟨K,_,hk⟩ := pulse_weight (by norm_num : (0:ℝ) ≤ 1)
  obtain ⟨C,d,hC,hd,h⟩ := shape_pulse_ritz (W:=W) (B:=B) q zero_lt_one hk
  refine ⟨C,d,hC,hd,?_⟩
  intro φ m A s w h₁ k hk y hy a hp z x R
  exact h₁.shot_ritz hk hy z (mul_pos hC (Real.exp_pos _)).le
    (h h₁ hk hy (h₁.shot_unit hk hy) hp z x R)

open Tangent.Cylindrical Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open Tangent.Radii
theorem shape_edge_square (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (q : Plan β) (B : ℝ) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ A in atTop, ∀ {φ : UnitTorusMollifier} {m : Method q.setup} {s : Gauge W φ m B A} {w : Input}
      {N θ M : ℝ} (d : Board s w N θ M) {j : ℕ} (hj : j ≤ Tangent.Radii.count N A θ),
      level s N θ j < s.grid.k → ∀ (z : ℕ → Ω) (x : UnitTorus),
      Edge (d.site hj) z x (A^2*Real.sqrt (d.site hj).S) (Real.exp (-(ξ*A^2))) := by
  obtain ⟨C,c,hC,hc,h⟩ := shape_edge_constants (W:=W) (B:=B) q
  refine ⟨c/4,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (Real.log (C/(10*q.setup.δ))/(c/2)),
    eventually_ge_atTop (100*Real.log (2*Real.pi))] with A ha hb hp
  intro φ m s w N θ M d j hj hu z x
  let a := d.site hj
  let p := s.scheduled d.fit d.small hj
  have hr : 2*Real.pi*Real.sqrt a.S ≤ 1 := by
    have hl := d.radius_upper hj
    have he : Real.sqrt a.S = Tangent.Radii.radius N A θ j :=
      (congrArg Real.sqrt (d.site_time hj)).trans (Real.sqrt_sq (d.fit.pos hj).le)
    rw [he,←Real.log_le_log_iff (mul_pos (by positivity) (d.fit.pos hj)) zero_lt_one,
      Real.log_mul (by positivity) (d.fit.pos hj).ne',Real.log_one]
    linarith only [hp,hl]
  let R := A^2*Real.sqrt a.S
  have ht := h (d.room.self_of_nhds) hu p.arc hr z x R
  obtain ⟨u,hs,hh⟩ := ht
  refine ⟨u,hs,hh.trans (mul_le_mul_of_nonneg_left ?_ a.positive.le)⟩
  apply (Real.sqrt_le_iff).mpr
  refine ⟨(Real.exp_pos _).le,?_⟩
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hz : R / Real.sqrt a.S = A^2 := mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr a.positive).ne'
  change C * Real.exp (-c*(R/Real.sqrt a.S))/(10*q.setup.δ) ≤ _
  rw [hz,mul_div_right_comm,←Real.exp_log (div_pos hC hd),←Real.exp_add,
    sq (Real.exp _),←Real.exp_add,Real.exp_le_exp]
  have hi := mul_le_mul_of_nonneg_right (le_self_pow₀ ha (by decide : 2 ≠ 0)) hc.le
  linarith only [hi,(div_le_iff₀ (half_pos hc)).mp hb]

end Board
end Gauge
end Critical.Shield.Method.Vary
end
