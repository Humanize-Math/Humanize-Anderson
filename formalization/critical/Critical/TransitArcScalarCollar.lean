import Critical.TransitArcScalarBuffer
import Critical.TransitArcScalarBand

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcScalarCollarInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 550000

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

open Cubic.Feed (Wide)

theorem EarlyRows.start_deviation {g b : ℝ} {F T : Bloc →ₗ[ℝ] ℝ}
    (h : EarlyRows N g b F T) (hn : Wide N) (hg : N*g^2 ≤ 64) :
    |N*b-N*g^2| ≤ 1/Tangent.Origin.root N^2 := by
  have hp := zero_lt_one.trans_le hn.1
  have ht : 1 ≤ Tangent.Origin.root N := by linarith only [hn.2.1]
  have hr := zero_lt_one.trans_le ht
  rw [← mul_sub,abs_mul,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left h.value hp.le).trans ?_
  have hw : 3*(N*g^2) ≤ 1000 := by linarith only [hg]
  refine le_trans (b:=1/Tangent.Origin.root N^5) ?_ (one_div_le_one_div_of_le
    (by positivity) (pow_le_pow_right₀ ht (by decide)))
  rw [show N*(3*g*(g/1000/Tangent.Origin.root N^5)) =
    (3*(N*g^2)/1000)/Tangent.Origin.root N^5 by ring]
  exact div_le_div_of_nonneg_right ((div_le_one (by norm_num)).mpr hw) (by positivity)

theorem early_margin {H : ℝ}
    (hx : Trajectory.Body.Safe β J M x) (hb : 0 < β)
    (hn : 0 < N) (hl : N ≤ M) (hr : -M ≤ r) (hy : y ≤ -(2*β)*M)
    (ha : ‖kinetic x‖ ≤ Meter.radius) (hK : Meter.LeadingBounds K)
    (hH : 1 ≤ H) (hKH : 2*K ≤ β*H) :
    (Meter.leading (kinetic x)/N)*(y-r)+2/H ≤ 1/(N*x.2.1^2) := by
  let a := kinetic x
  let d := Meter.leading a
  let c := 2*Real.pi^2/x.2.1^2 * Real.sqrt (G x).det
  have hm := hn.trans_le hl
  have ht := (abs_le.mp hx.clock).1
  have hc : (1-2*β/1000)*M ≤ c := by
    refine (le_div_iff₀ hm).mp ?_
    unfold c
    linarith only [ht]
  have hd : 0 < d := Meter.leading_positive ha
  have h₁ : 1/d ≤ K := (hK.2 a ha).2.1
  have h₂ : 2 ≤ d*β*H := by
    linarith only [(div_le_iff₀ hd).mp h₁,mul_le_mul_of_nonneg_left hKH hd.le]
  refine Cubic.Feed.Scalar.clock_margin hn hl hb hd hr hy hc ?_ h₂ (zero_lt_one.trans_le hH)
  have he : 0 < Trajectory.Body.Link.root a := Meter.radius_exists.choose_spec.2 a ha
  change _ = (2*Real.pi^2*Trajectory.Body.Link.root a)⁻¹/N *
    (2*Real.pi^2/x.2.1^2*Trajectory.Body.Link.root a)
  rw [show 2*Real.pi^2/x.2.1^2*Trajectory.Body.Link.root a =
    (2*Real.pi^2*Trajectory.Body.Link.root a)/x.2.1^2 by ring,div_mul_div_comm,
    inv_mul_cancel₀ (by positivity)]

end Gauge
end Critical.Shield.Method.Vary
