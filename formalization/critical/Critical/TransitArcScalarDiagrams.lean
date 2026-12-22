import Critical.TransitArcScalarContact

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcScalarDiagramInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Room

variable (h : g.Room (-M,x,0)) (hw : ∀ᶠ u in 𝓝 (-M,x,(0:State)), g.Room u)


open Cubic.Feed (Low Covariances tangentSize pairSize)
open LinearFlow.Meter (metricSymbol)

local notation "endTime" => -β*M


variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual
variable {f d₀ : ℝ} {e : State}



open Cubic.Feed (packet limitAt contrastPath relativeJumps Wide)
local notation "dir" => TwoLoop.Return.Difference.direction


open Cubic.Feed (cubicGap)

variable {h}

variable {H : ℝ}

open Cubic.Warm
open Cubic.Feed.Scalar (base mark Splits Errors residual)
open LinearFlow.Meter.Trace (FixedWindow)

def ScalarDiagrams (h : g.Room (-M,x,0)) (e : State) (L : Coordinates.Kinetic)
    (s₀ y N σ : ℝ) : Prop :=
  let r := Real.log s₀
  let V := h.records s₀ (readingVelocity s₀ x.2.1 e)
  Cubic.Feed.Each g.grid.logPoint (g.grid.firstFace r) (g.grid.firstFace y) r y (fun n z =>
    Splits law₀ (Readout.reference h.data) (V n z) z σ L (Cubic.Feed.Scalar.residual N r z/8))

def ArcDiagrams (h : g.Room (-M,x,0)) (e : State) (L : Coordinates.Kinetic)
    (y N σ f d₀ : ℝ) : Prop :=
  ∃ θ, Fit N M θ ∧ h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀ ∧
    h.ScalarDiagrams e L (Tangent.Radii.radius N M θ 0) y N σ

include hw in
theorem ArcDiagrams.remainders
    (d : h.ArcDiagrams e L y N σ f d₀)
    (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (he : EvidenceLift W φ m B J R f d₀ N) (hs : 0 < σ)
    (hy : y ≤ -(2*β)*M) (q₁ : g.Shot (endTime))
    (hn₀ : Wide N) (hm : MovingProbes m) (he₁ : Cubic.Feed.Early β M)
    (hfix : FixedWindow N) (hL : ‖L‖ ≤ 1) (ha : ‖kinetic x‖ ≤ Meter.radius)
    (hsmall : ‖kinetic x‖ ≤ Tangent.Origin.root N/N) :
    h.ArcRemainders e L y N σ f d₀ := by
  obtain ⟨θ,p,hd,hdiag⟩ := d
  refine ⟨θ,p,hd,?_⟩
  let t := Tangent.Radii.radius N M θ 0
  let X := readingVelocity t x.2.1 e
  have hr : -M ≤ Real.log t := duo_start p hn
  have ht : Real.log t < endTime := (first_early p).trans_lt
    (by linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos])
  have hg : 0 < x.2.1 := h.data.g_positive.trans_eq (values h.pos x h.inside).2.1
  have hv : forward t x.2.1 X = (0,e,0) := reading_forward (p.pos (Nat.zero_le _)) hg e
  let r := Real.log t
  have hy' : y < endTime := hy.trans_lt (mul_lt_mul_of_pos_right
    (by linarith only [q.beta]) g.pos)
  have hk := g.grid.first_le (hy'.le.trans q₁.arc.2)
  intro n hₙ z hz hu
  have hc := hₙ.2.trans hk
  obtain ⟨hl,_⟩ := duo_face g hr ht hc
  have hw₁ : z ∈ Ico r (endTime) := ⟨hu.1,hu.2.trans_lt hy'⟩
  have hu₀ : h.DuoProbe hl.le hz (forward t x.2.1 X) N σ f d₀ := by
    rw [hv]
    exact hd.1 n ⟨hₙ.1,hc⟩ hl hz hw₁
  have hc₀ := he p hi hx h hw hs.le t X hl hz (hr.trans hu.1) hw₁.2 hu₀
  have hs₀ : Cubic.Feed.Loops law₀ (Readout.reference h.data) z (h.records t X n) :=
    Cubic.Feed.loops_of_active (h.active hl.le hz) (h.safe_meas hl.le)
      (h.finite_jet hw hl.le (forward t x.2.1 X)) (h.records_balanced hm t X hl.le hz)
  have he₀ : Real.sqrt (radiusTime z) ≤ 1/N := by
    have hh := he₁.small (z/2) (by linarith only [hu.2,hy])
    rw [radiusTime,Real.sqrt_sq (Real.exp_pos _).le]
    rw [radiusTime,← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(z/2)=z by push_cast; ring] at hh
    exact hh.trans (one_div_le_one_div_of_le (zero_lt_one.trans_le hn₀.1) p.low)
  exact hc₀.fixed_errors hn₀ hs hs₀ hfix hL ha hsmall he₀ (hdiag n hₙ z hz hu)

end Room
end Gauge
end Critical.Shield.Method.Vary
