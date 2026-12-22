import Critical.TransitArcGainFormula
import Critical.TransitArcGainMoment
import Critical.TransitArcBackEstimate
import Critical.TransitArcSourceTests
import Critical.ClockProfilePredict

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGainForceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Cubic.Feed (Wide Early meanSize tangentSize pairSize)

def rowGain (R : ℝ) := 2048*(320*R+1)

theorem reflected (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (p : Fit N M θ) (hr : ReflectedLaw W φ m B N) (ht : y ≤ -(2*β)*M) :
    Cubic.Feed.Reflected law₀ a₀ y (h.records s₀ X j y) := by
  intro k
  have he : (a₀).ω (-k) = (a₀).ω k := TwoLoop.Physical.symbol_even (G:=h.data.G) k
  simp only [Cubic.Feed.P,h.ordinary_observed s₀ X hj hy,hr p hi hx hj hy ht k,
    Cubic.coeff,multiplier,he,Complex.mul_im,Complex.ofReal_im,zero_mul,mul_zero,add_zero,and_self]

include hw in
theorem gain_force (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (p : Fit N M θ) (hr : ReflectedLaw W φ m B N) (ht : y ≤ -(2*β)*M)
    (ha : OrdinaryLaw W φ m B J R N) (hm : MovingProbes m)
    (hn : Wide N) (he : Cubic.Feed.Early β M) (hL : ‖L‖ ≤ σ) (hR : 0 ≤ R)
    (hb : radiusTime y*‖Cubic.Feed.B law₀ (h.records s₀ X j y) 0‖ ≤ tangentSize (H₀) σ)
    (hc : Cubic.Feed.Covariances law₀ a₀ y (h.records s₀ X j y) L (pairSize N σ r y)) :
    ‖h.kineticForce s₀ X j y - h.massRate s₀ X L j y‖ ≤
      driftRate N σ r y + rowGain R/N*‖h.kineticTrace s₀ X j y - L‖ := by
  have hp := zero_lt_one.trans_le hn.1
  have ht' : y ≤ -β*M := ht.trans (mul_le_mul_of_nonneg_right
    (by linarith only [q.beta]) g.pos.le)
  have hs := (he.small _ ht').trans (one_div_le_one_div_of_le hp p.low)
  have hs' := hs.trans ((div_le_one hp).mpr hn.1)
  have hσ := (norm_nonneg _).trans hL
  have hh : 0 < H₀ := by linarith only [hn.2.1]
  obtain ⟨hu,hz⟩ := ha p hi hx h s₀ X hj hy ht
  have hd : Cubic.Feed.Diagonal law₀ y (h.records s₀ X j y) (meanSize (H₀))
      (tangentSize (H₀) σ) := ⟨hu,hz,hb⟩
  have hf := Cubic.Feed.series_of_active (h.active hj hy) (h.safe_meas hj)
    (h.finite_jet hw hj (forward s₀ x.2.1 X)) (h.records_balanced hm s₀ X hj hy)
  have hc' := hf.amplification hs' (by unfold pairSize; positivity) hd hc
    (h.reflected s₀ X hj hy hi hx p hr ht)
    (fun _ hk => hd.sharp hs (hn.small_mean.trans (by norm_num))
      (h.ordinary_sharp s₀ X hj hy hi hx p hR) hk a₀)
  rw [show 1024*(2*(320*R+1)/N) = rowGain R/N by unfold rowGain; ring] at hc'
  exact hc'.trans (add_le_add (hn.price (Alarm.Mass.pos y).le hs (norm_nonneg _) hL) le_rfl)

end Room
end Gauge
end Critical.Shield.Method.Vary
