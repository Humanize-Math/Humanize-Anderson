import Critical.TransitArcGainForce
import Critical.TransitArcBackRow
import Critical.TransitArcBackClosing

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGainTestsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Cubic.Feed (Low Covariances tangentSize pairSize)
open LinearFlow.Meter (metricSymbol)

local notation "endTime" => -β*M

def GainTests (h : g.Room (-M,x,0)) (s₀ : ℝ) (X : Bloc) (L : Coordinates.Kinetic)
    (r y N σ : ℝ) :=
  (∀ n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace (endTime)), ∀ t ∈ g.grid.arc n,
    t ∈ Icc r (endTime) →
      Cubic.Feed.ZeroTest law₀ t (h.records s₀ X n t) (tangentSize (Tangent.Origin.root N) σ)) ∧
  ∀ n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace y), ∀ t ∈ g.grid.arc n, t ∈ Icc r y →
    let V := h.records s₀ X n t
    Covariances law₀ (Readout.reference h.data) t V L (pairSize N σ r t)

variable {h} {s₀ : ℝ} {e : State}

include hw in
theorem GainTests.rate
    (d : h.GainTests s₀ (readingVelocity s₀ x.2.1 e) L r y N σ)
    (h₀ : OrdinaryLaw W φ m B J R N) (hm : MovingProbes m) (p : Fit N M θ)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (hy : y ≤ -(2*β)*M) (q₁ : g.Shot (endTime))
    (hn : Cubic.Feed.Wide N) (he : Cubic.Feed.Early (β/4) M)
    (hR : 0 ≤ R) (hN : 320*R ≤ Tangent.Origin.root N) (hσ : 0 ≤ σ) (ht : 0 < s₀)
    (hc : g.TerminalControl x e (Real.exp (β/2*M)*σ))
    (hL : ‖L‖ ≤ σ) (hr : ReflectedLaw W φ m B N) (he₁ : Cubic.Feed.Early β M)
    (hs : Cubic.Feed.fees g.grid.logPoint (h.massSignal s₀ (readingVelocity s₀ x.2.1 e))
      (g.grid.firstFace r) (g.grid.firstFace (endTime)) ≤ σ/N) :
    let X := readingVelocity s₀ x.2.1 e
    ∀ n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace y), ∀ t ∈ g.grid.arc n, t ∈ Icc r y →
      ‖h.kineticForce s₀ X n t - h.massRate s₀ X L n t‖ ≤
        driftRate N σ r t + rowGain R/N*‖h.kineticTrace s₀ X n t - L‖ ∧
      ‖h.massAdjust s₀ X L n t‖ ≤ driftScale N σ := by
  intro X
  have hb : radiusTime (endTime)*‖h.massSignal s₀ X (g.grid.firstFace (endTime)) (endTime)‖ ≤
      Real.exp (β/2*M)*σ := by
    rw [show X = readingVelocity s₀ x.2.1 e from rfl,h.signal_physical hw q₁ ht]
    exact hc h hw q₁
  have hy' : y ≤ endTime := hy.trans (mul_le_mul_of_nonneg_right
    (by linarith only [q.beta]) g.pos.le)
  have hk := g.grid.first_le (hy'.trans q₁.arc.2)
  intro n hn' t ht' hu
  have hn₁ := hn'.2.trans hk
  have hv := h.backwards_zero hw hm p hi hx hn he hR hN hσ q₁ s₀ X d.1 hs hb
    ⟨hn'.1,hn₁⟩ ht' ⟨hu.1,hu.2.trans hy'⟩ (hu.2.trans hy)
  have hn₂ := hn₁.trans q₁.bound
  refine ⟨h.gain_force hw s₀ X hn₂ ht' hi hx p hr (hu.2.trans hy)
    h₀ hm hn he₁ hL hR hv (d.2 n hn' t ht' hu),?_⟩
  have hz := (h₀ p hi hx h s₀ X hn₂ ht' (hu.2.trans hy)).1
  refine le_trans ?_ (Cubic.Feed.mean_price (by linarith only [hn.2.1] :
    512 ≤ Tangent.Origin.root N) (norm_nonneg _) hL)
  rw [massAdjust,_root_.norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans
    (Cubic.Feed.mark_bound (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hz zero_le_two)))
    (norm_nonneg _)

end Room
end Gauge
end Critical.Shield.Method.Vary
