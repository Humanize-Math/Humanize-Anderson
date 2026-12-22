import Critical.TransitArcScalarThirdWindows
import Critical.TransitArcOriginScale

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcStartVariationInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Cubic.Warm
open Cubic.Feed (duoScale Wide ZeroTest tangentSize)
local notation "Input" => ℝ × State × State
local notation "Op" => UnitTorusOperator
variable {U : (ℕ → Ω) → Op} {p₀ : Shot.MotionData g U} {c₀ d₀ f : ℝ}


variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual


variable {h} {e : State}
local notation "endTime" => -β*M


open Cubic.Ordered (Jumps Tiny basic marked Improved)




open Cubic.Feed.Scalar (ThirdSpeed cycles_actual third_speed)



theorem ThirdWindows.initial (w : ThirdWindows W φ m B J R f d₀ N)
    (p : Fit N M θ) (hi : MeanPath.Interior (g.sample (b r)) P R u)
    (hx : Trajectory.Body.Safe β J M (b r)) (fr : g.FreeLevel (b r))
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N)
    (hm : cellMassSpeed M N J σ b r) (hj : J ≤ Tangent.Origin.root N) :
    let t := Tangent.Radii.radius N M θ 0
    let z := Real.log t
    let X := readingVelocity t (b r).2.1 (arcDirection b r l (σ • L))
    let V := fr.around.self_of_nhds.records t X (g.grid.firstFace z) z
    Cubic.Price (radiusTime z) (σ/Tangent.Origin.root N^147) (Cubic.Feed.variation law₀ V 0 0) := by
  intro t z X V
  let H := Tangent.Origin.root N
  have hh : 1 ≤ H := by unfold H;linarith only [w.wide.2.1]
  have hp := zero_lt_one.trans_le hh
  have hs' : σ ≤ H*σ := le_mul_of_one_le_left hs.le hh
  have ha : |t^2 * deriv (fun u => (b u).1) r| ≤ 1000*(H*σ) :=
    (origin_mass p hm hs).trans ((mul_le_mul_of_nonneg_right hj hs.le).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num)))
  have hb : |l| ≤ 800*(H*σ) :=
    (origin_slope hl hs).trans ((div_le_self (by positivity) (Real.one_le_sqrt.mpr w.wide.1)).trans
      (mul_le_mul_of_nonneg_left hs' (by norm_num)))
  have hc : ‖H⁻¹ • L‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < H⁻¹)]
    exact mul_le_one₀ (inv_le_one_of_one_le₀ hh) (norm_nonneg _) hL
  have hd := w.start hi hx fr p (mul_pos hp hs) ha hb hc
  rw [smul_smul,show H*σ*H⁻¹ = σ by field_simp,
    show (H*σ)/Tangent.Origin.root N^148 = σ/Tangent.Origin.root N^147 by
      change H*σ/H^148 = σ/H^147
      field_simp;ring] at hd
  exact hd

end Room
end Gauge
end Critical.Shield.Method.Vary
