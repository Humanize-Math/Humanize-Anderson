import Critical.TransitArcCellWindow
import Critical.FastColumnTest

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance firstCellScaleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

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
local notation "τ" => RealAxis.HeatSymbol.time

open Critical.Trajectory.FirstContact.Outer.Residual
local notation "Op" => UnitTorusOperator

local notation "H₀" => UnitTorusL2
local notation "P₀" => Seed.product P
variable {D' ε H E : ℝ} {n : ℕ}


variable {f g : H₀} {x' : State} {d : ℝ} {a₁ a₂ : UnitTorus}


local notation "Z₀" => Tape 0


theorem cell_screenJet_smul {t : ℝ} (ht : 0 < t) (ha : ‖a‖ < 1/8)
    (L : Coordinates.Kinetic) (x : ℝ) :
    Meter.screenJet t a (x • L) = x • Meter.screenJet t a L := by
  have hh := (Meter.screen_jet ht ha L).scomp_of_eq 0
    ((hasDerivAt_id' (0:ℝ)).mul_const x) (zero_mul x).symm
  simp only [Function.comp_def,one_mul] at hh
  have h := Meter.screen_jet ht ha (x • L)
  simp_rw [smul_smul] at h
  exact h.unique hh

theorem firstMark_scale (ha : ‖a‖ < 1/8) (L : Coordinates.Kinetic) {d : ℝ}
    (hd : 0 < d) (b : ℝ → State) (σ r : ℝ) (z : ℕ → Ω) :
    s.firstMark a L b σ r z = d*s.firstMark a (d⁻¹ • L) b (d*σ) r z := by
  simp only [firstMark,Meter.jetEnergy,cell_screenJet_smul (s.grid.pos _) ha,
    Meter.FiniteColumn.q_smul,mul_inv_rev]
  rw [mul_sub,mul_inv_cancel_left₀ hd.ne']
  rw [← mul_assoc d, mul_left_comm d σ⁻¹ d⁻¹, mul_inv_cancel₀ hd.ne',mul_one]

theorem firstSpread.rescale {μ : Measure Ω} {X Y : Ω → ℝ} (h : firstSpread μ X C N)
    (he : ∀ z, Y z = d*X z) : firstSpread μ Y (d*C) N := by
  obtain ⟨c,hi,hb⟩ := h
  have hu : (fun z => (Y z-d*c)^2) = fun z => d^2*(X z-c)^2 := by
    funext z
    rw [he,← mul_sub,mul_pow]
  refine ⟨d*c,?_,?_⟩
  · rw [hu]; exact hi.const_mul _
  rw [hu,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hb (sq_nonneg d)).trans_eq (by ring)

theorem firstSpread.increase {μ : Measure Ω} {X : Ω → ℝ} (h : firstSpread μ X C N)
    (hc : 0 ≤ C) (hcd : C ≤ d) (hn : 0 < N) : firstSpread μ X d N := by
  obtain ⟨c,hi,hb⟩ := h
  refine ⟨c,hi,hb.trans ?_⟩
  gcongr

end Gauge
end Critical.Shield.Method.Vary
