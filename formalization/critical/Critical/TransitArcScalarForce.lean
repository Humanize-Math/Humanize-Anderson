import Critical.TransitArcLoopReads

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Origin
set_option maxHeartbeats 370000
variable {N σ : ℝ}
local notation "H" => Origin.root N

theorem Wide.angular_force (h : Wide N) (hs : 0 ≤ σ) :
    512*(2048*pairCost (2048*(allowanceScale N * (1/Real.sqrt N) * duoScale N σ/4000257))) ≤
      σ/(H)^35 := by
  have hn := h.1
  have hh : 1 ≤ H := by linarith only [h.2.1]
  have hv := zero_lt_one.trans_le hh
  have hm := Stay.traceMass_nonneg
  have hu : 128*Stay.traceMass + 1 ≤ H := by linarith only [h.2.2,h.2.1]
  have hp := zero_lt_one.trans_le hn
  have hw : 0 ≤ allowanceScale N := by unfold allowanceScale;positivity
  have hc : 512*2048*20480*2048 ≤ (H)^3 :=
    le_trans (by norm_num : (512:ℝ)*2048*20480*2048 ≤ 4000000000^3)
      ((pow_le_pow_left₀ (by norm_num) h.2.1 _).trans (pow_le_pow_right₀ hh (by decide)))
  let A := allowanceScale N * (1/Real.sqrt N) * duoScale N σ/4000257
  have hA : 0 ≤ A := by unfold A duoScale;positivity
  have hx : A ≤ 1/(H)^49*((H)^10*σ) :=
    (div_le_self (by unfold duoScale;positivity) (by norm_num : (1:ℝ) ≤ 4000257)).trans
      (mul_le_mul_of_nonneg_right h.external.1 (show 0 ≤ (H)^10*σ by positivity))
  refine le_trans (b:=(512*2048*20480*2048)*(128*Stay.traceMass+1)*A)
    (le_of_eq (by unfold pairCost A;ring)) ?_
  exact (mul_le_mul (mul_le_mul hc hu (by positivity) (by positivity))
    hx hA (by positivity)).trans_eq (by field_simp;ring)

end Critical.Tangent.Cubic.Feed
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSlopeForceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local notation "a₀" => Readout.reference h.data
local notation "H₀" => Tangent.Origin.root N
open Cubic.Feed (Wide meanSize tangentSize pairSize)



open Cubic.Warm
open Cubic.Feed (duoScale Low)
open LinearFlow.Meter (metricSymbol)

include hw in
theorem scalar_force (hm : MovingProbes m) (s₀ : ℝ) (X : Bloc)
    (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (e : Evidence law₀ (h.records s₀ X j y) (radiusTime y) N σ)
    (hu : radiusTime y ≤ 1/16) (hn : Wide N) (hs : 0 ≤ σ) :
    ‖h.kineticForce s₀ X j y‖ ≤ σ/(H₀)^35 := by
  obtain ⟨U,h₁,hv,_,hc,hd,_⟩ := e
  have hp := Alarm.Mass.pos y
  have ha := h.active hj hy
  have hh := residual_stencil h₁ (matrixCube_of_upper h.data.symm h.data.cube) hv hd
  have he := h.records_balanced hm s₀ X hj hy
  have hf := ha.sources (h.safe_meas hj) (h.finite_jet hw hj (forward s₀ x.2.1 X)) he
  have ht := duo_force h₁ hv hc hh hf (fun k => Cubic.warm_small hp.le k)
  have hu₀ : ‖h.kineticForce s₀ X j y‖ ≤ 512*‖h.kineticForce s₀ X j y‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
  exact hu₀.trans ((mul_le_mul_of_nonneg_left
    (Cubic.Feed.project_unsmooth hp.le hu ht) (by norm_num)).trans (hn.angular_force hs))

end Room
end Gauge
end Critical.Shield.Method.Vary
