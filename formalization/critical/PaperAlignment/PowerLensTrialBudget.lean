import PaperAlignment.PowerLensTrialStart
import PaperAlignment.PowerLensProbePrice
import PaperAlignment.PowerLensGlobal
import PaperAlignment.PowerLensRelay
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcLensTrialBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
set_option maxRecDepth 3500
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



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

open Shot Even.Pieces
variable {δ : ℝ} (hδ : 0 < δ)

theorem trial_jump_short_global_moments (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hh : 103 < m.H) (hs : δ ≤ 1) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {H : ℝ},
        TrialBudget s w (Tangent.Radii.radius N A θ 0) X H →
      ∀ {k : ℕ} (hk : k ≤ Tangent.Radii.count N A θ),
      ∀ {t : ℝ} (e : s.Shot t) (u : PT),
      Bound ν₀ 256 (d.shortRowEntry hδ hk X e.bound e.arc u)
        (Real.exp ((historyExponent m+56)*A)*H) := by
  filter_upwards [charged_moment W φ m B hh,Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (Room.crudeReserve q B)),Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (3*shortRate δ β))] with N h hr hl
  intro A θ M s w d ha hw X H hv k hk t e u
  have hp := s.pos
  have hh := h d ha hw X hv.global
  have hu := Real.exp_le_exp.mpr d.fit.low
  rw [show historyExponent m+56 = historyExponent m+52+4 by ring]
  exact d.short_row_all hδ hs hh (by decide) (hr.trans hu) (hl.trans hu) hk e.bound e.arc u


end Board
end Gauge
end Critical.Shield.Method.Vary
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensTrialPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot


variable {K₀ : ℝ}





variable {x : UnitTorus} {z z' : ℕ → Ω} {I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))




variable {F c ξ U₀ : ℝ} {d}



variable {X : TangentV} {H η δ S : ℝ} {a : PulseInitial q} {g : ℕ} {e}
variable {σ₁ : ℝ} (hσ₁ : 0 < σ₁) (uσ₁ : σ₁ ≤ 1/100)
theorem lens_trial_probe_cost {u : ℝ} (hK : 2 ≤ K₀) (hK' : 6*(K₀+2) ≤ historyExponent m)
    (V : Input) (hH : 0 ≤ H) (ht : shortSize s V ≤ 4*H) (hδ : 0 < δ)
    {i : ℕ} (hc : 4*‖S‖+1 ≤ A^i) (he : A^i ≤ Real.exp A) :
    S*shortSize s V*earlierDecayFloor δ (historyExponent m*A)
        (u*Real.exp y/earlierDilation n/Real.exp y) + Real.exp (-(K₀+1)*A)*H ≤
      A^i * Real.exp (-(δ/earlierDilation n*u)) * H + 2 * Real.exp (-(K₀+1)*A) * H := by
  have hA := s.pos
  have hd : 0 < earlierDilation n := by unfold earlierDilation;positivity
  have hs : S ≤ ‖S‖ := (le_abs_self _).trans_eq (Real.norm_eq_abs _).symm
  have h : S*shortSize s V ≤ A^i * H := (mul_le_mul hs ht (shortSize_nn s V) (norm_nonneg _)).trans
    (le_trans (le_of_eq (show ‖S‖ * (4*H) = 4 * ‖S‖ * H by ring))
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans hc) hH))
  let T := δ/earlierDilation n*u
  have h₀₀ : A^i * Real.exp (-(min T (historyExponent m*A))) ≤
      A^i * Real.exp (-T) + Real.exp (-(K₀+1)*A) := by
    rcases le_total T (historyExponent m*A) with e | e
    · rw [min_eq_left e];exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [min_eq_right e]
    refine le_trans (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
      (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right hK' hA.le,mul_le_mul_of_nonneg_right hK hA.le,hA])
  unfold earlierDecayFloor
  rw [show δ*(u*Real.exp y/earlierDilation n/Real.exp y) = T by unfold T;field_simp;ring]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le) le_rfl) ?_
  rw [mul_right_comm _ H]
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_right h₀₀ hH) le_rfl)
    (le_of_eq (by unfold T;ring))

end Board
end Gauge
end Critical.Shield.Method.Vary
end
