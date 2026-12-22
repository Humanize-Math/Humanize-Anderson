import Critical.MeterExponent
import Critical.MeterSigned

/-! A physical first moment over the good samples gives the two-sided
directional estimate. There is no input about derivatives of the
observation, clipping, or the switches. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open RollingNoise.Six

namespace Shot
variable (p : s.Shot y) {v : Input} {X V : ℝ}

def drift (h : s.Room w) (v : Input) (Z : (ℕ → Ω) → Scales A) :=
  p.differential w v (h.jet v Z (s.grid.firstFace y))

def Measured (w v : Input) (V : ℝ) : Prop :=
  ‖v‖ ≤ Real.exp (8*A) ∧
  ∃ (h : s.Room w) (Z : (ℕ → Ω) → Scales A) (E : Set (ℕ → Ω)),
    Coupled φ (Seed.copy W 0) Z ∧ MeasurableSet E ∧
    (ν₀).real Eᶜ ≤ Real.exp (-(crudePrice m+2)*A) ∧
    (∀ᵐ z ∂(ν₀).restrict E, h.good (s.grid.firstFace y) z) ∧
    |∫ z in E, p.drift h v Z z ∂ν₀| + 5*Real.exp (-A) ≤ V

private theorem signed_price {X Y n : ℝ} (h : X ≤ Real.exp (-(Y+2)*n))
    {D : ℝ} (hd : D ≤ Real.exp (Y*n)) :
    X*Real.exp ((Y+1)*n) + (2*Real.exp (Y*n) + 2*D)/Real.exp ((Y+1)*n) ≤
      5*Real.exp (-n) := by
  refine (add_le_add (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
    (div_le_div_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))) (Real.exp_pos _).le)).trans_eq ?_
  rw [← Real.exp_add,show -(Y+2)*n+(Y+1)*n = -n by ring,
    ← add_mul, mul_div_assoc,← Real.exp_sub,show Y*n-(Y+1)*n = -n by ring]
  ring

theorem Measured.balanced {p : s.Shot y} (hs : p.Measured w v V)
    (ha : s.Account X) (hw : ∀ᶠ u in 𝓝 w, s.Room u) :
    p.Balanced w v V := by
  obtain ⟨hv,h,Z,E,hc,hm,hx,hg,hb⟩ := hs
  have he := exp_secants ha p hw hv le_rfl
  have hd := path_differential v hw hc p.bound hg
  obtain ⟨f,hi,hz,hq,hl,hf,hu⟩ := he.signed hm (p.regular hw hd)
  exact ⟨E,h.jet v Z (s.grid.firstFace y),f,Real.exp (crudePrice m*A),
    Real.exp ((crudePrice m+1)*A),hm,hd,hi,hz,hq,hf,he,Real.exp_pos _,
    (add_le_add hu (signed_price hx hl)).trans hb⟩

end Shot
end Gauge
end Critical.Shield.Method.Vary
