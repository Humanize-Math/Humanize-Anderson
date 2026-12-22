import PaperAlignment.UniformFeed
import PaperAlignment.UniformReturn
import Critical.TangentDuoReturn
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance uniformMassFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1120000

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

include hw in
theorem PathProbes.scaled_mass
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (he : EvidenceLift W φ m B J R f d₀ N) (hs : 0 < σ)
    (hm : MovingProbes m)
    (hn₀ : Wide N)
    (hR : 0 ≤ R) (hN : 320*R ≤ Tangent.Origin.root N)
    (hC : 0 ≤ C) (hc : g.TerminalControl x e (C*σ))
    (q₁ : g.Shot (endTime)) (hl : BackLaw W φ m B f d₀ M) (fr : g.FreeLevel x)
    (hg' : ‖x.2.1‖ ≤ 1) (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ) :
    ∀ {y : ℝ} (p₀ : g.Shot y), Real.log (Tangent.Radii.radius N M θ 0) ≤ y → y ≤ (endTime) →
    ∀ v ≤ (endTime), radiusTime v ≤ (η)*radiusTime y →
    let t := Tangent.Radii.radius N M θ 0
    radiusTime v * |p₀.massRow h hw t (readingVelocity t x.2.1 e)| ≤
      radiusTime y * (32*(1+C)*σ) := by
  intro y p₀ hl₀ hy v hv₁ hv₂ t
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
  have hz₀ : ∀ n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace (endTime)), ∀ z ∈ g.grid.arc n,
      z ∈ Icc r (endTime) →
        Cubic.Feed.ZeroTest law₀ z (h.records t X n z) (tangentSize (Tangent.Origin.root N) σ) := by
    intro n hn' z hz hu
    refine h.zero_on_closed hw t X hr ht hn'.2 ?_ hz hu
    intro w hw' hw₀
    obtain ⟨U,hu₁,hu₂,_,ha,_⟩ := he' n hn' w hw' hw₀
    exact Cubic.Warm.zero_test hu₁ hu₂ (ha.trans (mul_le_mul_of_nonneg_left
      (hn₀.duo hs.le) (Alarm.Mass.pos w).le))
  have hm₀ : radiusTime (endTime)*‖h.massSignal t X (g.grid.firstFace (endTime)) (endTime)‖ ≤
      C*σ := by
    rw [show X = readingVelocity t x.2.1 e from rfl,
      h.signal_physical hw q₁ (p.pos (Nat.zero_le _))]
    exact hc h hw q₁
  obtain ⟨_,hD,_,h₂⟩ := hl
  have hfe : Cubic.Feed.fees g.grid.logPoint (h.massSignal t X)
      (g.grid.firstFace r) (g.grid.firstFace (endTime)) ≤ σ/N := by
    refine h₂ h X hi hx fr q₁ le_rfl hg' p.positive.le p.low hs.le ?_ ?_
    · rw [hv]
      exact hsp
    intro n hₙ hₖ
    rw [hv]
    exact hD h hₖ hw hg' hs.le hsp (d.2 n hₙ hₖ)
  have hu : y ≤ endTime := hy
  have hk := g.grid.first_le (hu.trans q₁.arc.2)
  have hk' := g.grid.first_le (hl₀.trans p₀.arc.2)
  rw [← h.signal_row hw p₀, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Alarm.Mass.pos y).le
  have ha : 0 ≤ tangentSize (η) σ := by
    have hh : 0 < (η) := by linarith only [hn₀.2.1]
    unfold tangentSize
    positivity
  have hroot : 2 ≤ (η) := by linarith only [hn₀.2.1]
  have hroot' : (η) ≤ N := by
    have hh : 1 ≤ (η) := by linarith only [hroot]
    exact (le_self_pow₀ hh (show 100 ≠ (0:ℕ) by decide)).trans_eq
      (hundred (zero_lt_one.trans_le p.positive.le))
  refine Cubic.Feed.scaled_return (F:=h.massFeed t X) g.grid.logPoint_mono q₁.arc
    hroot hC hs.le ?_ ?_ (hfe.trans (div_le_div_of_nonneg_left hs.le
      (by linarith only [hroot]) hroot')) hm₀ ⟨hk',hk⟩ p₀.arc ⟨hl₀,hu⟩ hv₁ hv₂
  · intro l hl z hz _
    exact h.massSignal_deriv hw hm t X (hl.2.trans q₁.bound) hz
  · intro l hl z hz hv'
    have hₗ := hl.2.trans q₁.bound
    exact h.massFeed_scaled hw hm t X hₗ hz ha
      (h.ordinary_mass t X hₗ hz hi hx p hR hN) (hz₀ l hl z hz hv')

end Room
end Gauge
end Critical.Shield.Method.Vary
