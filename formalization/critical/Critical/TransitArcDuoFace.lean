import Critical.TransitArcDuoClosed
import Critical.TransitArcRooms
import Critical.OriginFieldRamp

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcDuoFaceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

namespace Room

variable (h : g.Room (-M,x,0)) (hw : ∀ᶠ u in 𝓝 (-M,x,(0:State)), g.Room u)



open Cubic.Feed (ZeroTest)
local notation "endTime" => -β*M

theorem duo_start (p : Fit N M θ) (hn : 100 ≤ Real.log N) :
    -M ≤ Real.log (Tangent.Radii.radius N M θ 0) := by
  have he := Real.log_le_log (half_pos (Real.exp_pos _)) (p.brackets (Nat.zero_le _)).1
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num : (2:ℝ) ≠ 0),
    Real.log_exp,p.time_zero] at he
  linarith only [hn,he,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem duo_face (g : Gauge W φ m B M) (hr : -M ≤ r) (ht : r < endTime)
    (hj : j ≤ g.grid.firstFace (endTime)) :
    j < g.grid.k ∧ g.grid.logPoint j < endTime := by
  have h₀ : g.grid.logPoint j < endTime := by
    cases j with
    | zero =>
      have hb := Real.log_le_log (Real.sqrt_pos.mpr (g.grid.pos 0)) g.initial_radius
      rw [Real.log_div (Real.exp_pos _).ne' (by norm_num : (2:ℝ) ≠ 0),Real.log_exp] at hb
      rw [Mesh.logPoint,Nat.zero_min]
      exact lt_of_le_of_lt (hb.trans (sub_le_self _
        (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))) (hr.trans_lt ht)
    | succ j =>
      exact lt_of_not_ge fun he => (not_le.mpr (show j < g.grid.firstFace (endTime) from hj)) (g.grid.first_le he)
  have he : g.grid.logPoint g.grid.k = endTime := by
    rw [Mesh.logPoint,min_self,g.grid.stop,Real.sqrt_eq_rpow,← Real.exp_mul,Real.log_exp]
    ring
  exact ⟨lt_of_not_ge fun hn => (not_le.mpr h₀) (he.symm.trans_le (g.grid.logPoint_mono hn)),h₀⟩

include hw in
theorem zero_on_closed (s₀ : ℝ) (X : Bloc) (hr : -M ≤ r) (ht : r < endTime)
    (hj : j ≤ g.grid.firstFace (endTime))
    (hc : ∀ t ∈ g.grid.arc j, t ∈ Ico r (endTime) →
      ZeroTest law₀ t (h.records s₀ X j t) A)
    (hy : y ∈ g.grid.arc j) (hu : y ∈ Icc r (endTime)) :
    ZeroTest law₀ y (h.records s₀ X j y) A := by
  rcases hu.2.eq_or_lt with he|he
  · subst y
    obtain ⟨hk,h₀⟩ := duo_face g hr ht hj
    refine h.zero_limit hw s₀ X hk.le hy ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (le_mem_nhds ht),
      mem_nhdsWithin_of_mem_nhds (le_mem_nhds h₀),self_mem_nhdsWithin]
      with t h₁ h₂ h₃
    have hu' : t < endTime := h₃
    exact hc t ⟨h₂,hu'.le.trans hy.2⟩ ⟨h₁,hu'⟩
  exact hc y hy ⟨hu.1,he⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
