import Critical.TangentWindTests
import Critical.TangentThirdCosts
import Critical.TangentThirdRead

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThirdStepFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}


open Tangent.Origin

namespace Gauge


variable (s : Gauge W φ m B A) (p : Fit N A θ) (hu : β ≤ 1/100000000)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (e : Bounds)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "σ₀" => Tangent.Radii.radius N A θ 0
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def table (i : ℕ) :=
  (s.scheduled p hu (min_le_right i endIndex)).channels hw.self_of_nhds σ₀

/-- U is measured at exactly the same upper faces as b, m, z. In particular
the tangent is the physical, safe-restricted tangent, and its two external
propagators have been stripped before the change of radius. -/
def thirdBlock : Bounds :=
  {e with U := fun i => (s.table p hu hw i).cost ν₀ (rad i ^ 2)}

theorem table_good (i : ℕ) : (s.table p hu hw i).Good ν₀ :=
  (s.scheduled p hu (min_le_right i endIndex)).channels_good hw.self_of_nhds σ₀ hw

theorem table_variance (i : ℕ) (X : Tangent.Match.Velocity MatrixData) :
    (s.measurements p hu hw e).b i X =
      (Cubic.variance ν₀ ((s.table p hu hw i).channels X)).re :=
  ((s.scheduled p hu (min_le_right i endIndex)).marginal_variance hw.self_of_nhds hw σ₀ X).symm

theorem table_spectrum (i : ℕ) (X : Tangent.Match.Velocity MatrixData) (k : Grid 4) :
    (s.scheduled p hu (min_le_right i endIndex)).spectrum hw.self_of_nhds hw σ₀ X k =
      (Cubic.avg ν₀ ((s.table p hu hw i).change k k X)).re :=
  ((s.scheduled p hu (min_le_right i endIndex)).marginal_spectrum hw.self_of_nhds hw σ₀ X k).symm

theorem table_initial (hg : 0 < g)
    (h : (s.table p hu hw 0).Initial ν₀ (rad 0 ^ 2) a b g
      (N^(1/2000:ℝ)*g^3*(g*N^(-1/50:ℝ))) (N^(1/2000:ℝ)*g^3)) :
    (s.thirdBlock p hu hw e).Cubic N g a b :=
  h.columns hg (s.table_good p hu hw 0)

/-- This is the cubic line of Readings.Step, with the exact factor dᵢ.
The source is measured as a physical increment, before rescaling by U. -/
theorem table_step (h : Regime C N θ) (hg : 0 < g) (hq : g^2*N ≤ 64)
    (hc : 1 ≤ C) (X : Tangent.Match.Velocity MatrixData) (H : ℝ) (hj : j < endIndex)
    (h₀ : Cubic.Price (rad j ^ 2) M ((s.table p hu hw j).readings ν₀ X))
    (h₁ : Cubic.Price (rad (j+1) ^ 2) (N^(1/5000:ℝ)*g^3*H)
      ((s.table p hu hw (j+1)).readings ν₀ X - (s.table p hu hw j).readings ν₀ X)) :
    let b := (h.geometry p hg hq).budget h.ready
    let T := s.measurements p hu hw (s.thirdBlock p hu hw e)
    T.U (j+1) X ≤ b.C*b.d j*T.U j X + b.a*b.g^3*H := by
  have ha := (h.geometry p hg hq).step_large j hj
  have hs : rad j ^ 2 ≤ rad (j+1) ^ 2 :=
    pow_le_pow_left₀ (p.pos hj.le).le ((one_le_div (p.pos hj.le)).mp ha) _
  have hn := h₀.sharp.nonnegative
  have ht := h₀.advance hs h₁
  rw [← div_pow,← inv_div,inv_pow] at ht
  exact ht.trans (add_le_add (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (inv_nonneg.mpr (sq_nonneg _)) hc) hn) le_rfl)

end Gauge
end Critical.Shield.Method.Vary
