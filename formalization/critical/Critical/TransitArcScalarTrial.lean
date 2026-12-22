import Critical.TransitArcScalarPath
import Critical.TransitArcScalarFlight
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcScalarTrialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {H : ℝ} {w : Fast}
local notation "η" => Tangent.Origin.root N

/-- Scalar assumptions before extracting the endpoint comparison. They
are measured on the very same records as the kinetic calculation. -/
def Trial (h : g.Room (-M,x,0)) (e : State) (L : Coordinates.Kinetic) (w : Fast)
    (s₀ y N σ δ H : ℝ) : Prop :=
  let r := Real.log s₀
  let V := h.records s₀ (readingVelocity s₀ x.2.1 e)
  let c := Meter.leading (kinetic x)
  let d := Meter.leadingMark (kinetic x) L
  c ≤ H ∧ |h.scalarValue e s₀ N σ c d r*(N*σ) - w.1| ≤ N^(-(2*δ))*(N*σ) ∧
  Cubic.Feed.Each g.grid.logPoint (g.grid.firstFace r) (g.grid.firstFace y) r y (fun n z =>
    let b := Cubic.Feed.Scalar.base law₀ (V n z)
    Cubic.Feed.Scalar.Range H N c d b ∧ N*b ≤ H ∧
    Cubic.Feed.Scalar.Errors law₀ (Readout.reference h.data) (V n z) σ N c d r z)

theorem scalar_first_price {A B D : ℝ} (hb : |B| ≤ D) (hw : 0 < D)
    (hn : 1 ≤ N) (hd : 0 ≤ δ)
    (ha : |A*D-B| ≤ N^(-(2*δ))*D) : |A| ≤ 2 := by
  have he : N^(-(2*δ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith only [hd])
  have hx := (abs_sub_le (A*D) B 0)
  rw [sub_zero,sub_zero,abs_mul,abs_of_pos hw] at hx
  exact le_of_mul_le_mul_right (by
    linarith only [hx,hb,ha,mul_le_mul_of_nonneg_right he hw.le] : |A| * D ≤ 2*D) hw

include hw in
theorem PathProbes.flight
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (hs : 0 < σ)
    (hy : y ≤ -(2*β)*M) (q₀ : g.Shot y)
    (hn₀ : Wide N) (ha : TurnPrices W φ m B J R f d₀ N)
    (hl : TurnLaw W φ m B f d₀ M) (fr : g.FreeLevel x) (hf : 0 < f)
    (hg' : ‖x.2.1‖ ≤ 1) (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ)
    (he₁ : Cubic.Feed.Early β M) (q₁ : g.Shot (endTime))
    (he : EvidenceLift W φ m B J R f d₀ N) (hm : MovingProbes m)
    (hy₀ : -M/100 ≤ y) (hd : δ < 1/200)
    (hH : 2*H^5 ≤ (η)^2) (hH' : H ≤ (η)^75) (hd₀ : 0 ≤ δ)
    (h₁ : |w.1| ≤ N*σ) (h₂ : w.2 = (N*σ) • L)
    (ht : h.Trial e L w (Tangent.Radii.radius N M θ 0) y N σ δ H) :
    let V := h.terminalChannels q₀ e
    ∃ b₀ v₀ : ℝ, Meter.Flight N (N*σ) H δ (kinetic x) L w
      (Cubic.Feed.Scalar.base law₀ V) (Cubic.Feed.Scalar.mark law₀ V σ) b₀ v₀ := by
  intro V
  let s₀ := Tangent.Radii.radius N M θ 0
  let Y := h.records s₀ (readingVelocity s₀ x.2.1 e)
  let r := Real.log s₀
  let i := g.grid.firstFace r
  let j := g.grid.firstFace y
  let c := Meter.leading (kinetic x)
  let d₁ := Meter.leadingMark (kinetic x) L
  have hr : r ≤ y := (first_early p).trans hy₀
  have hij := g.grid.first_le (hr.trans q₀.arc.2)
  obtain ⟨hl₀,hinit,hpath⟩ := ht
  have hu := scalar_first_price h₁ (mul_pos (zero_lt_one.trans_le hn₀.1) hs) hn₀.1 hd₀ hinit
  have hi₀ : h.ScalarInputs e s₀ y N σ c d₁ := by
    refine ⟨hu,H,hH,hH',?_⟩
    intro n hₙ z hz hv
    obtain ⟨ha',_,he'⟩ := hpath n hₙ z hz hv
    exact ⟨ha',he'⟩
  have hval := d.scalar hw p hn hb hi hx hs hy q₀ hn₀ ha hl fr hf hg' hsp he₁ q₁ he hm hy₀ hd hi₀
  have hv : V = Y j y := (h.terminal_slots q₀ (p.pos (Nat.zero_le _)) e).trans
    (q₀.records_eq h s₀ (readingVelocity s₀ x.2.1 e)).symm
  obtain ⟨hstart,hb₀,_⟩ := hpath i ⟨le_rfl,hij⟩ r
    (g.scheduled p hb (Nat.zero_le _)).arc ⟨le_rfl,hr⟩
  obtain ⟨hfinish,hb₁,_⟩ := hpath j ⟨hij,le_rfl⟩ y q₀.arc ⟨hr,le_rfl⟩
  rw [hv]
  exact ⟨Cubic.Feed.Scalar.base law₀ (Y i r),Cubic.Feed.Scalar.mark law₀ (Y i r) σ,
    hstart,hfinish,hl₀,hb₀,hb₁,hu,hinit,hval,h₂⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
