import Critical.TransitArcLoopOrdinary
import Critical.TransitArcLoopLayers
import Critical.TransitArcLoopLaw
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcLoopThirdInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual
variable {f d₀ : ℝ} {e : State}



open Cubic.Feed (packet limitAt contrastPath relativeJumps Wide)
local notation "dir" => TwoLoop.Return.Difference.direction


open Cubic.Feed (cubicGap)
def ThirdControl (μ : Measure (ℕ → Ω)) (a : RealAxis.HeatSymbol) (V : ℕ → ℝ → Cubic.Channels (ℕ → Ω))
    (Y : ℕ → ℝ → Coordinates.Kinetic) (tick : ℕ → ℝ) (i j : ℕ) (r y N σ : ℝ) : Prop :=
  (∀ p q : Fin 4, ∀ l, ‖contrastPath μ a V Y (dir p q) l i r‖ ≤
    limitAt N (packet N σ) r r l/4) ∧
  (∀ p q : Fin 4, ∀ l, relativeJumps tick (contrastPath μ a V Y (dir p q) l) i j
    (fun u => limitAt N (packet N σ) r u l) ≤ 1/4) ∧
  Cubic.Feed.Each tick i j r y (fun n u => ∀ p q : Fin 4, ∀ l, let k := dir p q;
    let d := (metricSymbol (Y n u) k : ℂ);
    ‖cubicGap μ a u (V n u) d k l + cubicGap μ a u (V n u) d (-k) l‖ ≤
      limitAt N (packet N σ) r u l/16)

def ThirdTests (h : g.Room (-M,x,0)) (e : State) (s₀ y N σ f d₀ : ℝ) :=
  let r := Real.log s₀
  let X := readingVelocity s₀ x.2.1 e
  (∀ n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace (endTime)), ∀ (hn : n < g.grid.k)
    {t : ℝ} (ht : t ∈ g.grid.arc n), t ∈ Ico r (endTime) →
      h.DuoProbe hn.le ht (0,e,0) N σ f d₀) ∧
  ThirdControl law₀ (Readout.reference h.data) (h.records s₀ X)
    (h.kineticTrace s₀ X) g.grid.logPoint
    (g.grid.firstFace r) (g.grid.firstFace y) r y N σ

variable {h}

include hw in
theorem ThirdTests.layers
    (d : h.ThirdTests e (Tangent.Radii.radius N M θ 0) y N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (he : EvidenceLift W φ m B J R f d₀ N) (hs : 0 < σ)
    (hy : y ≤ -(2*β)*M) (q₀ : g.Shot y)
    (hn₀ : Wide N) (ha : AngleLaw W φ m B J R N) (q₁ : g.Shot (endTime)) :
    h.LayerTests e (Tangent.Radii.radius N M θ 0) y N σ f d₀ := by
  let t := Tangent.Radii.radius N M θ 0
  let X := readingVelocity t x.2.1 e
  have hr : -M ≤ Real.log t := duo_start p hn
  have ht : Real.log t < endTime := (first_early p).trans_lt
    (by linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos])
  have hg : 0 < x.2.1 := h.data.g_positive.trans_eq (values h.pos x h.inside).2.1
  have hv : forward t x.2.1 X = (0,e,0) := reading_forward (p.pos (Nat.zero_le _)) hg e
  let r := Real.log t
  have he' (n) (hn' : n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace (endTime)))
      (z) (hz : z ∈ g.grid.arc n) (hu : z ∈ Ico r (endTime)) :
      Evidence law₀ (h.records t X n z) (radiusTime z) N σ := by
    obtain ⟨hk,_⟩ := duo_face g hr ht hn'.2
    exact he p hi hx h hw hs.le t X hk hz (hr.trans hu.1) hu.2
      (by rw [hv]; exact d.1 n hn' hk hz hu)

  have hy' : y < endTime := hy.trans_lt (mul_lt_mul_of_pos_right
    (by linarith only [q.beta]) g.pos)
  have hk := g.grid.first_le (hy'.le.trans q₁.arc.2)
  have hstart : g.grid.logPoint 0 ≤ r :=
    (g.grid.logPoint_mono (Nat.zero_le _)).trans (g.scheduled p hb (Nat.zero_le _)).arc.1
  refine ⟨d.1,d.2.1,d.2.2.1,?_⟩
  intro n hn' z hz hu i j l
  have hh := hn'.2.trans q₀.bound
  obtain ⟨Y,hY,hv₀,hc,_⟩ := he' n ⟨hn'.1,hn'.2.trans hk⟩ z hz ⟨hu.1,hu.2.trans_lt hy'⟩
  refine ⟨d.2.2.2 n hn' z hz hu i j l,?_⟩
  have hω : (Readout.reference h.data).ω (-(dir i j)) = (Readout.reference h.data).ω (dir i j) :=
    TwoLoop.Physical.symbol_even (G:=h.data.G) _
  exact Cubic.Feed.plain_force (LoopReflection.real_tangent h hw hh hz t X (dir i j))
    (by rw [Cubic.coeff,Cubic.coeff,multiplier,multiplier,hω]) hn₀ hs.le
    (ha p hi hx h t X hh hz (hu.2.trans hy) r hstart i j l) hY hv₀ hc

end Room
end Gauge
end Critical.Shield.Method.Vary
