import Critical.TransitArcScalarCollar

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcScalarStripInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def ScalarRemainders (h : g.Room (-M,x,0)) (e : State) (L : Coordinates.Kinetic)
    (s₀ y N σ : ℝ) : Prop :=
  let r := Real.log s₀
  let V := h.records s₀ (readingVelocity s₀ x.2.1 e)
  let c := Meter.leading (kinetic x)
  let d := Meter.leadingMark (kinetic x) L
  Cubic.Feed.Each g.grid.logPoint (g.grid.firstFace r) (g.grid.firstFace y) r y (fun n z =>
    Cubic.Feed.Scalar.Errors law₀ (Readout.reference h.data) (V n z) σ N c d r z)

def ArcRemainders (h : g.Room (-M,x,0)) (e : State) (L : Coordinates.Kinetic)
    (y N σ f d₀ : ℝ) : Prop :=
  ∃ θ, Fit N M θ ∧ h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀ ∧
    h.ScalarRemainders e L (Tangent.Radii.radius N M θ 0) y N σ

include hw in
theorem PathProbes.variance
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (hs : 0 < σ)
    (hy : y ≤ -(2*β)*M) (q₀ : g.Shot y)
    (hn₀ : Wide N) (ha : TurnPrices W φ m B J R f d₀ N)
    (hl : TurnLaw W φ m B f d₀ M) (fr : g.FreeLevel x) (hf : 0 < f)
    (hg' : ‖x.2.1‖ ≤ 1) (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ)
    (he₁ : Cubic.Feed.Early β M) (q₁ : g.Shot (endTime))
    (hm : MovingProbes m) (hy₀ : -M/100 ≤ y)
    (hbase : ScalarAtBase W φ m B J N hb) (hkin : ‖kinetic x‖ ≤ Meter.radius)
    (hband : N*x.2.1^2 ∈ Icc (2:ℝ) 64)
    (hK : Meter.LeadingBounds K) (hH : 1 ≤ H) (hKH : 2*K ≤ β*H)
    (hN : 6*H ≤ Tangent.Origin.root N^2)
    (herr : h.ScalarRemainders e L (Tangent.Radii.radius N M θ 0) y N σ) :
    h.VarianceBand e L (Tangent.Radii.radius N M θ 0) y N σ H := by
  let t := Tangent.Radii.radius N M θ 0
  let X := readingVelocity t x.2.1 e
  have hr : -M ≤ Real.log t := duo_start p hn
  have ht : Real.log t < endTime := (first_early p).trans_lt
    (by linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos])
  let r := Real.log t
  have hy' : y < endTime := hy.trans_lt (mul_lt_mul_of_pos_right
    (by linarith only [q.beta]) g.pos)
  have hk := g.grid.first_le (hy'.le.trans q₁.arc.2)
  have hstart : r ≤ y := (first_early p).trans hy₀
  let i := g.grid.firstFace r
  let j := g.grid.firstFace y
  let V := h.records t X
  let b₁ n z := Cubic.Feed.Scalar.base law₀ (V n z)
  let c₀ := Meter.leading (kinetic x)
  let hp := g.scheduled p hb (Nat.zero_le _)
  have hij := g.grid.first_le (hstart.trans q₀.arc.2)
  have he' : Cubic.Feed.Each g.grid.logPoint i j r y (fun n =>
      Cubic.Feed.Scalar.Law N r c₀ (b₁ n)) := by
    intro n hₙ z hz hu
    obtain ⟨hl',_⟩ := duo_face g hr ht (hₙ.2.trans hk)
    have hs₀ : Cubic.Feed.Loops law₀ (Readout.reference h.data) z (V n) :=
      Cubic.Feed.loops_of_active (h.active hl'.le hz) (h.safe_meas hl'.le)
        (h.finite_jet hw hl'.le (forward t x.2.1 X)) (h.records_balanced hm t X hl'.le hz)
    let G := Cubic.Feed.Scalar.growth law₀ (Readout.reference h.data) z (V n z)
    refine ⟨G-c₀*(b₁ n z)^2,?_,(le_add_of_nonneg_right (abs_nonneg _)).trans (herr n hₙ z hz hu)⟩
    rw [add_comm,sub_add_cancel]
    exact Cubic.Feed.Scalar.base_deriv hs₀
  have hu₀ : y ≤ 0 := hy'.le.trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr q.beta.le) g.pos.le)
  have hr₀ : -3*N ≤ r := by linarith only [hr,p.high,g.pos]
  obtain ⟨hc,hch⟩ := d.changes hw p hn hb hi hx hs hy q₀ hn₀ ha hl fr hf hg' hsp he₁ q₁
  have hI : Cubic.Feed.Scalar.Interval g.grid.logPoint i j r y N :=
    ⟨g.grid.logPoint_mono,hp.arc,q₀.arc,hij,hr₀,hu₀,hn₀,hc⟩
  have hdev : |N*b₁ i r - N*x.2.1^2| ≤ 1/Tangent.Origin.root N^2 := by
    change |N*Cubic.Feed.Scalar.base law₀ (h.records t X (g.grid.firstFace r) r) - _| ≤ _
    rw [(hp.scalar_start h hw t σ X).1]
    exact (hbase hi hx fr p).start_deviation hn₀ hband.2
  have hb₀ := hI.band (Meter.leading_positive hkin) he' (fun n hₙ => (hch n hₙ).1)
    hband.1 hdev hH hN (fun z hz => early_margin hx q.beta (zero_lt_one.trans_le hn₀.1)
      p.low hr (hz.trans hy) hkin hK hH hKH)
  intro n hₙ z hz hu
  exact ⟨(hb₀ n hₙ z hz hu).1,(hb₀ n hₙ z hz hu).2,herr n hₙ z hz hu⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
