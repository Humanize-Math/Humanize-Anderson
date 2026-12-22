import Critical.AnnulusEvenEdge
import Critical.AnnulusFrozenPartial
import Critical.AnnulusEvenTiny

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenEdgeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 160000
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
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


open Shot.Backheat

def frozenSite (hj : j ≤ endIndex) : Contact (ℕ → Ω) β :=
  let p := s.scheduled d.fit d.small hj
  (h₀).frozenContact p.bound p.arc

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem frozen_site_matrix (hj : j ≤ endIndex) :
    (d.frozenSite hj).a.ω = matrixSymbol (h₀).data.G := rfl

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem frozen_site_time (hj : j ≤ endIndex) : (d.frozenSite hj).S = rad j ^ 2 := by
  change Real.exp (-(-Real.log (rad j))) ^ 2 = _
  rw [neg_neg,Real.exp_log (d.fit.pos hj)]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem frozen_edge_constants (q : Plan β) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
    ∀ {m : Method q.setup} {A : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {k : ℕ} (hk : k < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc k),
      let a := h.frozenContact hk.le hy
      2*Real.pi*Real.sqrt a.S ≤ 1 →
      ∀ (z : ℕ → Ω) (x : UnitTorus) (R : ℝ),
        Edge a z x R (Real.sqrt (C*Real.exp (-d*(R/Real.sqrt a.S))/(10*q.setup.δ))) := by
  obtain ⟨K,_,hk⟩ := pulse_weight (by norm_num : (0:ℝ) ≤ 1)
  obtain ⟨C,d,hC,hd,h⟩ := frozen_pulse_ritz (W:=W) (φ:=φ) (B:=B) q zero_lt_one hk
  refine ⟨C,d,hC,hd,?_⟩
  intro m A s w h₁ k hk y hy a hp z x R
  have hu : a.S ≤ 1 := by
    change RealAxis.HeatSymbol.time (-y) ≤ 1
    have hh : RealAxis.HeatSymbol.time (-y) ≤ RealAxis.HeatSymbol.time (-s.grid.logPoint (k+1)) := by
      rw [RealAxis.HeatSymbol.time,RealAxis.HeatSymbol.time,neg_neg,neg_neg]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hy.2) _
    rw [Mesh.logPoint_time,min_eq_left hk] at hh
    exact hh.trans (s.grid.unit _ hk)
  exact h₁.frozen_shot_ritz hk hy z (mul_pos hC (Real.exp_pos _)).le
    (h h₁ hk hy hu hp z x R)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem frozen_edge_square (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (B : ℝ) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ A in atTop, ∀ {m : Method q.setup} {s : Gauge W φ m B A} {w : Input}
      {N θ M : ℝ} (d : Board s w N θ M) {j : ℕ} (hj : j ≤ Tangent.Radii.count N A θ),
      level s N θ j < s.grid.k → ∀ (z : ℕ → Ω) (x : UnitTorus),
      Edge (d.frozenSite hj) z x (A^2*Real.sqrt (d.frozenSite hj).S) (Real.exp (-(ξ*A^2))) := by
  obtain ⟨C,c,hC,hc,h⟩ := frozen_edge_constants (W:=W) (φ:=φ) (B:=B) q
  refine ⟨c/4,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (Real.log (C/(10*q.setup.δ))/(c/2)),
    eventually_ge_atTop (100*Real.log (2*Real.pi))] with A ha hb hp
  intro m s w N θ M d j hj hu z x
  let a := d.frozenSite hj
  let p := s.scheduled d.fit d.small hj
  have hr : 2*Real.pi*Real.sqrt a.S ≤ 1 := by
    have hl := d.radius_upper hj
    have he : Real.sqrt a.S = Tangent.Radii.radius N A θ j :=
      (congrArg Real.sqrt (d.frozen_site_time hj)).trans (Real.sqrt_sq (d.fit.pos hj).le)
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
