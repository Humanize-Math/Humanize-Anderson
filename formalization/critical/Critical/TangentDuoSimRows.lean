import Critical.TangentDuoCombine
import Critical.TangentDuoReturn


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoActualFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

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


namespace Board

open Cubic.Feed.Scalar (markPrice)
open Room
local notation "endIndex" => Tangent.Radii.count N M θ
local notation "r₀" => Tangent.Radii.radius N M θ 0
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {H f d₀ : ℝ} {e : State}


open Cubic.Feed (endPrice)
local notation "s₀" => Tangent.Radii.radius M M θ 0


variable {C₀ K₀ : ℝ}

structure ActualRows (d : Board g (-M,x,0) N θ M₀)
    (p : FlatBoard d.room.self_of_nhds θ D₀) (e : State) (σ C₀ K₀ H : ℝ) : Prop where
  mass₁ : ∀ i ≤ (endIndex), |d.physicalReadings.m i (readingVelocity (r₀) x.2.1 e)| ≤ 4*(1+C₀)*σ
  mass₂ : ∀ i ≤ p.grid.part.count, |p.terminalRows.m i (readingVelocity (s₀) x.2.1 e)| ≤ 4*(1+C₀)*σ
  matrix₁ : ∀ i ≤ (endIndex), ‖d.physicalReadings.z i (readingVelocity (r₀) x.2.1 e)‖ ≤ 2*σ
  matrix₂ : ∀ i ≤ p.grid.part.count,
    ‖p.terminalRows.z i (readingVelocity (s₀) x.2.1 e)‖ ≤ endPrice K₀ 2*σ
  scalar₁ : ∀ i ≤ (endIndex),
    |d.physicalReadings.b i (readingVelocity (r₀) x.2.1 e)/σ| ≤ markPrice H/N
  scalar₂ : ∀ i < p.grid.part.count,
    |p.terminalRows.b i (readingVelocity (s₀) x.2.1 e)/σ| ≤ endPrice K₀ (markPrice H)/N

theorem actual_rows (d : Board g (-M,b r,0) N θ M₀)
    (p : FlatBoard d.room.self_of_nhds θ D₀)
    (h : PathInputs W φ m B J R f d₀ N M d.small) (t : PairThresholds C C₀ K₀ H J R β N M θ)
    (hi : MeanPath.Interior (g.sample (b r)) P R u) (hx : Trajectory.Body.Safe β J M (b r))
    (fr : g.FreeLevel (b r)) (hkin : ‖kinetic (b r)‖ ≤ Meter.radius)
    (hband : N*(b r).2.1^2 ∈ Icc (2:ℝ) 64)
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hmass : cellMassSpeed M N J σ b r)
    (hsl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hJ : 0 ≤ J) (hR : 0 ≤ R) (hf : 0 < f)
    (hC₀ : 0 ≤ C₀) (hK₀ : 0 ≤ K₀) (hd₀ : 0 ≤ δ) (hd : δ < 1/200)
    (hK : Meter.LeadingBounds K) (hH : Meter.LeadingBounds H) (hKH : 2*K ≤ β*H)
    (hpay : g.TerminalControl (b r) (arcDirection b r l (σ • L)) (C₀*σ))
    (hprob : d.room.self_of_nhds.PathProbes (arcDirection b r l (σ • L)) (r₀) N σ f d₀)
    (herr : d.room.self_of_nhds.ScalarRemainders (arcDirection b r l (σ • L)) L
      (r₀) (-(2*β)*M) N σ)
    (hend : d.room.self_of_nhds.EndRates (arcDirection b r l (σ • L)) (r₀) N σ K₀) :
    d.ActualRows p (arcDirection b r l (σ • L)) σ C₀ K₀ H := by
  let e := arcDirection b r l (σ • L)
  let h₀ := d.room.self_of_nhds
  have hc := hpay.mono (mul_le_mul_of_nonneg_right t.cost hs.le)
  have hg₀ := (h.scalar hi hx fr d.fit).positive
  have hg' : ‖(b r).2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg₀]
    have hu : 64 ≤ N := by linarith only [t.large,d.fit.high]
    nlinarith only [hband.2,mul_le_mul_of_nonneg_right hu (sq_nonneg (b r).2.1),
      sq_nonneg ((b r).2.1-1)]
  have he' : M ≤ Real.exp M := by linarith only [Real.add_one_le_exp M]
  have hsp := jet_speed d.fit hmass hs hL hsl (t.mass.trans he') (t.large.trans he')
  have hU : 0 ≤ markPrice H := by
    have := zero_lt_one.trans_le hH.1
    unfold Cubic.Feed.Scalar.markPrice Cubic.Feed.Scalar.startPrice
    positivity
  have hky : ∀ {y : ℝ} (q₀ : g.Shot y), Real.log (r₀) ≤ y → y ≤ -(2*β)*M →
      ‖q₀.kineticRow h₀ d.room (r₀) (readingVelocity (r₀) (b r).2.1 e)‖ ≤ 2*σ := by
    intro y q₀ hy₀ hy
    exact (hprob.axis_row (hu:=d.small) d.fit h.back hi hx fr q₀ hy hs hL hmass hsl t.mass t.large
      h.origin h.moving t.wide t.left h.masses hy₀ (by nlinarith only [q.beta,g.pos,hy]) hJ hd t.speed
      h.ordinary t.right hR t.height hc h.reflected hd₀ h.evidence h.fold h.angle t.regular h.turn
      h.law hf).kinetic_small (d.fit.pos (Nat.zero_le _)) hL hs.le
      (Real.rpow_le_one_of_one_le_of_nonpos d.fit.positive.le (by linarith only [hd₀]))
  have hvy : ∀ {y : ℝ} (q₀ : g.Shot y), Real.log (r₀) ≤ y → y ≤ -(2*β)*M →
      |q₀.varianceRow h₀ d.room (r₀) (readingVelocity (r₀) (b r).2.1 e)/σ| ≤ markPrice H/N :=
    hprob.marked_until d.fit t.regular d.small hi hx hs hL hmass hsl t.mass t.large
    t.wide h.turn h.law fr hf t.left t.right h.evidence h.moving hR t.height hc h.back h.scalar hkin
    hband hK hH hKH t.scalar t.regularity t.small herr
  obtain ⟨hlz,hlb⟩ := p.full_rows d.fit d.small hK₀ hU hprob hi hx hs t.regular t.wide h.turn h.law
    fr hf hg' hsp t.left h.moving h.back hend hky hvy
  let q₁ := g.strip_shot (show -M ≤ -β*M by
    linarith only [g.pos,mul_le_mul_of_nonneg_right d.small g.pos.le]) le_rfl
  have hmu : ∀ {y : ℝ} (q₀ : g.Shot y), Real.log (r₀) ≤ y → y ≤ -β*M →
      |q₀.massRow h₀ d.room (r₀) (readingVelocity (r₀) (b r).2.1 e)| ≤ 4*(1+C₀)*σ :=
    hprob.full_mass d.room d.fit t.regular d.small hi hx h.evidence hs h.moving
    t.wide hR t.height hC₀ hpay q₁ h.back fr hg' hsp
  refine ⟨?_,?_,?_,hlz,?_,hlb⟩
  · intro i hi'
    have hz := axis_radius_range d.fit t.first d.small hi'
    simp only [physicalReadings,measurements,min_eq_left hi']
    exact hmu (g.scheduled d.fit d.small hi') hz.1 (hz.2.trans
      (by linarith only [mul_nonneg q.beta.le g.pos.le]))
  · intro i _
    let z := g.flat_shot p.grid i
    change |z.massRow h₀ d.room (s₀) (readingVelocity (s₀) (b r).2.1 e)| ≤ _
    rw [← h₀.signal_row d.room z,h₀.signal_physical d.room z (p.grid.fit.pos (Nat.zero_le _)),
      ← h₀.signal_physical d.room z (d.fit.pos (Nat.zero_le _)),h₀.signal_row d.room z]
    exact hmu z ((p.grid.first_after d.fit).trans (p.grid.ordered (Nat.zero_le _))) (p.grid.interval i).2
  · intro i hi'
    have hz := axis_radius_range d.fit t.first d.small hi'
    simp only [physicalReadings,measurements,min_eq_left hi']
    exact hky (g.scheduled d.fit d.small hi') hz.1 hz.2
  intro i hi'
  have hz := axis_radius_range d.fit t.first d.small hi'
  simp only [physicalReadings,measurements,min_eq_left hi']
  exact hvy (g.scheduled d.fit d.small hi') hz.1 hz.2

end Board
end Gauge
end Critical.Shield.Method.Vary
