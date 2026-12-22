import Critical.TangentDuoPlateRelay
import Critical.SpatialRestartTwo

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance plateReturnFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}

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

variable {h : s.Room w} {D₀ : ℝ}

namespace PlatePulse
open Tangent.Match TwoLoop.Return.Difference Shot.Backheat Room Even Even.Pieces Board
open scoped ENNReal
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))
local instance plateReturnVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

open Shot Shot.Thermal
local notation "UV" => UnitTorusL2
variable {i n k o l j : ℕ} {t η ε κ D D' κ' U Z F a : ℝ} {z : ℕ → Ω} {x : UnitTorus}
  {v : Input} {V : ℕ → Op}
local notation "t₀" => s.grid.t (i+1)
local notation "r₀" => A^2*Real.exp t


def ticket (o n : ℕ) := exponent o n + (2*(o+4)+133)+2

def View.due {b : Contact (ℕ → Ω) β} {T : (ℕ → Ω) → Op} {S : Set (ℕ → Ω)}
    {a₁ a₂ : ℝ} (p : View P b T S a a₁ a₂) (o n : ℕ)
    (A r κ η : ℝ) (Z : (ℕ → Ω) → ℝ) (x : UnitTorus) (z : ℕ → Ω) :=
  A^(exponent o n)*‖p.density x r κ z‖ + A^(exponent o n)*Real.exp (-η*A)*‖Z z‖

theorem View.due_ge {b : Contact (ℕ → Ω) β} {T : (ℕ → Ω) → Op} {S : Set (ℕ → Ω)}
    {a₁ a₂ : ℝ} (p : View P b T S a a₁ a₂) (o n : ℕ)
    {A : ℝ} (hA : 0 ≤ A) (r κ η : ℝ) (Z : (ℕ → Ω) → ℝ) (x : UnitTorus) (z : ℕ → Ω) :
    A^(exponent o n)*(p.density x r κ z + Real.exp (-η*A)*Z z) ≤ p.due o n A r κ η Z x z := by
  rw [View.due,mul_assoc (A^_) (Real.exp _),← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_abs_self _)
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le)) (by positivity)

variable [StandardBorelSpace Ω]

/-- At each candidate the measured payment can be replaced by a single
localized density. The residual stays summable even after the relay. -/
theorem density_ticket (c : ℝ) (o n : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ A in atTop, ∀ {b : Contact (ℕ → Ω) β} {T : (ℕ → Ω) → Op} {S : Set (ℕ → Ω)}
      {a H ρ r : ℝ} (p : View P b T S a (A^2*H/a) (Real.exp ((c+14)*A))),
      Close W b T S a ρ (Real.exp (-39*A)) → 0 < a → MeasurableSet S →
      0 < ρ → ρ/4 ≤ 1 → (ν₀).real Sᶜ ≤ Real.exp (-256*((c+64)*A)) →
      0 < r → A^2*r ≤ A^30*((2/5*ρ)/4) → r^2 ≤ A^(o+4)*b.S →
      1/b.S ≤ Real.exp (3*A) →
      ∀ Z : (ℕ → Ω) → ℝ, Bound ν₀ 256 Z (Real.exp ((c+6)*A)) →
      ∀ x : UnitTorus, Allowance W ρ 128 (p.due o n A r κ (c+42) Z x)
        (A^(ticket o n)*H/a) (Real.exp ((c+16)*A)) 0 (Real.exp (-33*A)) := by
  filter_upwards [eventually_ge_atTop (16:ℝ), density_cost_limit c (o+4) hκ,
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(exponent o n):ℝ) 1
      (by norm_num)).eventually (ge_mem_nhds zero_lt_one)] with A hA hlimit he
  rw [Real.rpow_natCast,neg_one_mul,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)] at he
  intro b T S a H ρ r p hclose ha hm hρ hr hs hr' hv hrel hb Z hZ x
  have ha₀ : 0 < A := by linarith
  have ht := b.positive
  have hb' : 1/b.S^2 ≤ Real.exp (12*A) := by
    refine le_trans ?_ ((pow_le_pow_left₀ (by positivity) hb 2).trans ?_)
    · rw [div_pow,one_pow]
    rw [sq,← Real.exp_add,Real.exp_le_exp]; linarith
  have h₀ := p.localized_density hclose ha hm hρ hr hs x hr' hκ hA hv hrel hb' hlimit.1 hlimit.2
  have h₁ := h₀.pulse (hZ.limit (by decide : 128 ≤ (256:ℕ)))
    (pow_nonneg ha₀.le (exponent o n))
    (mul_nonneg (pow_nonneg ha₀.le (exponent o n)) (Real.exp_pos (-((c+42))*A)).le)
  refine h₁.mono (le_of_eq ?_) ?_ (mul_zero _).le ?_
  · rw [ticket,pow_add,pow_add]; ring
  · refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add];congr 1;ring
  have h₂ : Real.exp (-((c+42))*A)*Real.exp ((c+6)*A) ≤ Real.exp (-35*A) := by
    rw [←Real.exp_add,Real.exp_le_exp]; linarith
  have h₃ : 2 ≤ Real.exp A := by linarith only [Real.add_one_le_exp A,hA]
  rw [mul_assoc (A^_) (Real.exp _),←mul_add]
  refine (mul_le_mul he ((add_le_add le_rfl h₂).trans
    ((two_mul _).symm.le.trans (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le)))
    (by positivity) (Real.exp_pos _).le).trans_eq ?_
  rw [←Real.exp_add,←Real.exp_add];congr 1;ring

end PlatePulse
end Gauge
end Critical.Shield.Method.Vary

