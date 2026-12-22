import Critical.TangentDuoHeatLine
import Critical.TangentDuoSize

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoCrudeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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


open Channel Shot Cubic.Warm Board
namespace Room

local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "Z₀" => (ℕ → Ω)
local notation "H₀" => UnitTorusL2


theorem heatLine_crude (h : s.Room w) (a : Contact (ℕ → Ω) β)
    {l : ℕ} (hl : l ≤ s.grid.k) (z : ℕ → Ω) (F : UnitTorus → H₀) (p : Ends)
    {L : ℝ} (hb : ∀ x, ‖a.G z (F x)‖ ≤ L/a.S)
    (hg : (Room.motionBudget s:ℝ)*‖h.combined (π₁) l‖ ≤ (β/2)^2 * Shot.speed m A) :
    ‖h.heatLine a l z F p‖ ≤ (L/a.S)^2 * Real.exp ((historyExponent m+16)*A) := by
  have hn := (norm_nonneg _).trans (hb p.1)
  have hv : (β/2)^2 * Shot.speed m A ≤ Real.exp ((historyExponent m+16)*A) :=
    mul_le_of_le_one_left (Real.exp_pos _).le (by nlinarith only [q.setup.short,q.beta])
  have hj := (h.jointRate_bound (π₁) hl z).trans (hg.trans hv)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro u hu
  let T := h.jointRate (π₁) l z u
  have hT : ‖T‖ ≤ Real.exp ((historyExponent m+16)*A) := by
    refine ((h.jointRate (π₁) l z).le_opNorm _).trans ?_
    rw [hu,mul_one]
    exact hj
  change ‖⟪a.G z (F p.1),T (a.G z (F p.2))⟫_ℂ‖ ≤ _
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul (hb p.1)
    ((T.le_opNorm _).trans (mul_le_mul hT (hb p.2) (norm_nonneg _) (Real.exp_pos _).le))
      (norm_nonneg _) hn).trans_eq ?_)
  ring

theorem terminal_crude (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) (a : Contact (ℕ → Ω) β)
      {l : ℕ}, l ≤ s.grid.k → ∀ (z : ℕ → Ω) (F : UnitTorus → H₀) (p : Ends)
      {L : ℝ}, (∀ x, ‖a.G z (F x)‖ ≤ L/a.S) →
      ‖h.heatLine a l z F p‖ ≤ (L/a.S)^2 * Real.exp ((historyExponent m+16)*A) := by
  filter_upwards [Room.coord_small (W:=W) (B:=B) φ m,
    eventually_ge_atTop (4*φ.radius)] with A hc hφ
  intro s x h a l hl z F p L hb
  have heps : h.data.i.ε * φ.radius < 1 / 2 := by
    have hu : h.data.i.ε = Real.exp (-(-(-A))) := record_scale h.pos x
    rw [hu,neg_neg,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [s.pos,hφ,Real.add_one_le_exp A]
  exact h.heatLine_crude a hl z F p hb (hc h heps _ _ hl)

end Room
end Gauge
end Critical.Shield.Method.Vary
