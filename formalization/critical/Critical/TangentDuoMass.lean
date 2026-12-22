import Critical.TransitArcScalarSignal
import Critical.TransitArcBackSegment
import Critical.TangentDuoTable
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoMassInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem ShortTerminal.exact_price (h : v.ShortTerminal D₀ R T κ C)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j)) (ht : 0 < T)
    (hc : ∃ H : ℝ≥0, LipschitzWith H c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      MeanPath.Interior (v.sample (curve j p z (t,c t))) P R 0)
    (hi : i < k) (hn : 0 < N) (hl : N ≤ scale j) (hC : 0 ≤ C) :
    v.TerminalPath (physicalLine j p z c k i)
      (C*(Meter.arcWeight N j p z k/N)) := by
  filter_upwards [h.segments e w ht hc hd hi] with t hs ht' e₀ he
  exact (hs ht' e₀ he).mono (mul_le_mul_of_nonneg_left (naturalSize_part hn hl p z k) hC)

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
theorem PathProbes.mass_until
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (he : EvidenceLift W φ m B J R f d₀ N) (hs : 0 < σ)
    (hm : MovingProbes m)
    (hn₀ : Wide N) (he₀ : Cubic.Feed.Early (β/4) M)
    (hR : 0 ≤ R) (hN : 320*R ≤ Tangent.Origin.root N)
    (hc : g.TerminalControl x e (Real.exp (β/2*M)*σ))
    (q₁ : g.Shot (endTime)) (hl : BackLaw W φ m B f d₀ M) (fr : g.FreeLevel x)
    (hg' : ‖x.2.1‖ ≤ 1) (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ) :
    ∀ {y : ℝ} (p₀ : g.Shot y), Real.log (Tangent.Radii.radius N M θ 0) ≤ y → y ≤ -(2*β)*M →
    let t := Tangent.Radii.radius N M θ 0
    |p₀.massRow h hw t (readingVelocity t x.2.1 e)| ≤
      tangentSize (Tangent.Origin.root N) σ := by
  intro y p₀ hl₀ hy t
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
      Real.exp (β/2*M)*σ := by
    rw [show X = readingVelocity t x.2.1 e from rfl,
      h.signal_physical hw q₁ (p.pos (Nat.zero_le _))]
    exact hc h hw q₁
  obtain ⟨D₁,hD,_,h₂⟩ := hl
  have hfe : Cubic.Feed.fees g.grid.logPoint (h.massSignal t X)
      (g.grid.firstFace r) (g.grid.firstFace (endTime)) ≤ σ/N := by
    refine h₂ h X hi hx fr q₁ le_rfl hg' p.positive.le p.low hs.le ?_ ?_
    · rw [hv]
      exact hsp
    intro n hₙ hₖ
    rw [hv]
    exact hD h hₖ hw hg' hs.le hsp (d.2 n hₙ hₖ)
  have hu : y ≤ endTime := hy.trans (by linarith only [mul_nonneg q.beta.le g.pos.le])
  have hk := g.grid.first_le (hu.trans q₁.arc.2)
  have hk' := g.grid.first_le (hl₀.trans p₀.arc.2)
  change |p₀.massRow h hw t X| ≤ _
  rw [← h.signal_row hw p₀,h.massSignal_norm hw t X p₀.bound]
  exact h.backwards_zero hw hm p hi hx hn₀ he₀ hR hN hs.le q₁ t X hz₀ hfe hm₀
    ⟨hk',hk⟩ p₀.arc ⟨hl₀,hu⟩ hy

end Room

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {e : State}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem axis_slack (p : Tangent.Budget) {H : ℝ} (hp : 1 ≤ p.C)
    (hn : 0 ≤ N) (hH : 100*p.C*H ≤ N^(1/50:ℝ)) (hs : 0 ≤ σ) :
    H*σ ≤ 2*p.slack (N^(1/50:ℝ)*σ) := by
  have hh : 0 < 100*p.C := by linarith only [hp]
  rw [Budget.slack,← mul_div_assoc,le_div_iff₀ hh]
  nlinarith only [mul_le_mul_of_nonneg_right hH hs,mul_nonneg
    (Real.rpow_nonneg hn (1/50:ℝ)) hs]

namespace FlatBoard

theorem terminal_mass {D₀ : ℝ} {h : g.Room (-M,x,0)} (b : FlatBoard h θ D₀)
    {Q : ℝ} (he : g.TerminalControl x e Q) :
    let t := Tangent.Radii.radius M M θ 0
    |b.terminalRows.m b.grid.part.count (readingVelocity t x.2.1 e)| ≤ Q := by
  intro t
  have ht : 0 < t := b.grid.fit.pos (Nat.zero_le _)
  have hv : ∀ {z : ℝ}, z = -β*M → ∀ p : g.Shot z,
      |p.massRow h b.room t (readingVelocity t x.2.1 e)| ≤ Q := by
    rintro z rfl' p
    subst z
    rw [← h.signal_row b.room p,h.signal_physical b.room p ht]
    exact he h b.room p
  exact hv b.grid.last (g.flat_shot b.grid _)

theorem target_paid {D₀ : ℝ} {h : g.Room (-M,x,0)} (b : FlatBoard h θ D₀)
    {p : Tangent.Budget} (hj : p.J = b.grid.part.count) (hp : 1 ≤ p.C)
    (hn : 0 ≤ N) (hs : 0 ≤ σ)
    (hC : 100*p.C*C ≤ N^(1/50:ℝ)) (he : g.TerminalControl x e (C*σ)) :
    let t := Tangent.Radii.radius M M θ 0
    |b.terminalRows.m p.J (readingVelocity t x.2.1 e)| ≤ 2*p.slack (N^(1/50:ℝ)*σ) := by
  rw [hj]
  exact (b.terminal_mass he).trans (axis_slack p hp hn hC hs)

end FlatBoard

namespace Board
local notation "endIndex" => Tangent.Radii.count N M θ
local notation "time₀" => Tangent.Radii.radius N M θ 0

theorem first_mesh_target (d : Board g (-M,x,0) N θ M₀)
    {p : Tangent.Budget} (hj : p.J = endIndex) (hp : 1 ≤ p.C)
    (hs : 0 ≤ σ) (hC : 100*p.C ≤ N^(1/50:ℝ))
    (hf : ∀ {y : ℝ} (p₀ : g.Shot y), Real.log (time₀) ≤ y → y ≤ -(2*β)*M →
      |p₀.massRow d.room.self_of_nhds d.room (time₀) (readingVelocity (time₀) x.2.1 e)| ≤
        Cubic.Feed.tangentSize (Tangent.Origin.root N) σ) :
    |d.physicalReadings.m p.J (readingVelocity (time₀) x.2.1 e)| ≤
      2*p.slack (N^(1/50:ℝ)*σ) := by
  let p₀ := g.scheduled d.fit d.small (le_refl (endIndex))
  have hl := first_early d.fit
  have hu : -M/100 ≤ -(2*β)*M := by
    linarith only [mul_le_mul_of_nonneg_right d.small g.pos.le,g.pos]
  have he : Real.log (Tangent.Radii.radius N M θ (endIndex)) = -M/100 := by
    rw [Tangent.Radii.radius,if_neg (lt_irrefl _),Real.log_exp]
  have ho : 1 ≤ Tangent.Origin.root N :=
    Real.one_le_rpow d.fit.positive.le (by norm_num)
  have hσ : Cubic.Feed.tangentSize (Tangent.Origin.root N) σ ≤ 1*σ := by
    rw [one_mul]
    exact div_le_self hs (one_le_pow₀ ho)
  rw [hj]
  simp only [physicalReadings,measurements,min_self]
  exact (hf p₀ (hl.trans_eq he.symm) (he.le.trans hu)).trans (hσ.trans
    (axis_slack p hp (zero_le_one.trans d.fit.positive.le) (by rwa [mul_one]) hs))

end Board

end Gauge
end Critical.Shield.Method.Vary
