import Critical.TangentDuoSuffix
import Critical.TangentDuoGridRoute

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoCoupledFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1080000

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

/-- All mesh points, including the last two blocks of the second mesh,
use the same input velocity and the same normalization. -/
theorem both_axes (d : Board g (-M,b r,0) N θ M₀)
    (u₁ : FlatBoard d.room.self_of_nhds θ D₀)
    {p₂ : Tangent.Budget} (hlate : p₂.J = u₁.grid.part.count)
    (hp₂ : 1 ≤ p₂.C) (hR₂ : p₂.R ≤ Real.sqrt N) (hg₂ : p₂.g = (b r).2.1)
    {C₀ K₀ : ℝ} (hK₀ : 0 ≤ K₀) (h₁ : 100*p₂.C*endPrice K₀ 2 ≤ N^(1/50:ℝ))
    (h₂ : 100*p₂.C*endPrice K₀ (markPrice H) ≤ N^(1/50:ℝ))
    (h₃ : 100*p₂.C*C₀ ≤ N^(1/50:ℝ))
    {p : Tangent.Budget} (hj : p.J = endIndex) (hp : 1 ≤ p.C)
    (hr : Regime C N θ) (hC : 100*p.C ≤ N^(1/50:ℝ))
    (hmark : 100*p.C*markPrice H ≤ N^(1/50:ℝ))
    (hρ : p.R ≤ Real.sqrt N) (hg : p.g = (b r).2.1)
    (hi : MeanPath.Interior (g.sample (b r)) P R u) (hx : Trajectory.Body.Safe β J M (b r))
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hmass : cellMassSpeed M N J σ b r)
    (hsl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hj₀ : 0 ≤ J) (hj' : J ≤ M) (hM : 800 ≤ M)
    (hn₀ : Cubic.Feed.Wide N) (ha : TurnPrices W φ m B J R f d₀ N)
    (hl : TurnLaw W φ m B f d₀ M) (fr : g.FreeLevel (b r)) (hf : 0 < f)
    (he₁ : Cubic.Feed.Early β M) (he₀ : Cubic.Feed.Early (β/4) M)
    (he : EvidenceLift W φ m B J R f d₀ N) (hm : MovingProbes m)
    (hR : 0 ≤ R) (hN₀ : 320*R ≤ Tangent.Origin.root N)
    (hpay : g.TerminalControl (b r) (arcDirection b r l (σ • L)) (C₀*σ))
    (hcost : C₀ ≤ Real.exp (β/2*M))
    (hlaw : BackLaw W φ m B f d₀ M)
    (hbase : ScalarAtBase W φ m B J N d.small) (hkin : ‖kinetic (b r)‖ ≤ Meter.radius)
    (hband : N*(b r).2.1^2 ∈ Icc (2:ℝ) 64)
    (hK : Meter.LeadingBounds K) (hH : Meter.LeadingBounds H) (hKH : 2*K ≤ β*H)
    (hN : 6*H ≤ Tangent.Origin.root N^2)
    (hk₁ : 2*H^5 ≤ Tangent.Origin.root N^2) (hk₂ : H ≤ Tangent.Origin.root N^75)
    (ho : OriginAtBase W φ m B J N d.small) (hms : MassSwitchLaw W φ m B M)
    (hd : δ < 1/200) (hk : 64*(J+40) ≤ Tangent.Origin.root N)
    (h₀ : OrdinaryLaw W φ m B J R N) (hfl : ReflectedLaw W φ m B N) (hd₀ : 0 ≤ δ)
    (hfold : FoldLift W φ m B J R f d₀ N) (hang : AngleLaw W φ m B J R N)
    (hn : 100 ≤ Real.log N)
    (hprob : d.room.self_of_nhds.PathProbes (arcDirection b r l (σ • L)) (r₀) N σ f d₀)
    (herr : d.room.self_of_nhds.ScalarRemainders (arcDirection b r l (σ • L)) L
      (r₀) (-(2*β)*M) N σ)
    (hend : d.room.self_of_nhds.EndRates (arcDirection b r l (σ • L)) (r₀) N σ K₀) :
    let X := readingVelocity (r₀) (b r).2.1 (arcDirection b r l (σ • L))
    let Y := readingVelocity (s₀) (b r).2.1 (arcDirection b r l (σ • L))
    let S := N^(1/50:ℝ)*σ
    d.physicalReadings.D 0 X ≤ S/2 →
    d.physicalReadings.F 0 X ≤ 2*p.slack S →
    u₁.terminalRows.D 0 Y ≤ S/2 →
    u₁.terminalRows.F 0 Y ≤ 2*p₂.slack S →
    (∀ i < p.J, d.physicalReadings.StationaryStep p X S i) →
    (∀ i < p₂.J, u₁.terminalRows.StationaryStep p₂ Y S i) →
    d.physicalReadings.Axis p X S ∧ u₁.terminalRows.Axis p₂ Y S := by
  intro X Y S hD hF hD' hF' hfirst hlast
  have hc := hpay.mono (mul_le_mul_of_nonneg_right hcost hs.le)
  constructor
  · exact d.early_axis hj hp hr hC hmark hρ hg hi hx hs hL hmass hsl hj₀ hj' hM
      hn₀ ha hl fr hf he₁ he₀ he hm hR hN₀ hc hlaw hbase hkin hband hK hH hKH hN hk₁ hk₂ ho
      hms hd hk h₀ hfl hd₀ hfold hang hn hprob herr hD hF hfirst
  have hg₀ := (hbase hi hx fr d.fit).positive
  have hg' : ‖(b r).2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg₀]
    have hu : 64 ≤ N := by linarith only [hM,d.fit.high]
    nlinarith only [hband.2,mul_le_mul_of_nonneg_right hu (sq_nonneg (b r).2.1),
      sq_nonneg ((b r).2.1-1)]
  have he' : M ≤ Real.exp M := by linarith only [Real.add_one_le_exp M]
  have hsp := jet_speed d.fit hmass hs hL hsl (hj'.trans he') (hM.trans he')
  have hq : 1 ≤ p₂.g*Real.sqrt N := by
    apply (sq_le_sq₀ zero_le_one (mul_nonneg p₂.coupling.le (Real.sqrt_nonneg N))).mp
    rw [mul_pow,Real.sq_sqrt (zero_le_one.trans d.fit.positive.le),hg₂]
    linarith only [hband.1]
  refine u₁.final_axis hlate hp₂ d.fit.positive.le hs hR₂ hq h₁ h₂ h₃ hpay ?_ hD' hF' hlast
  have hU : 0 ≤ markPrice H := by
    have := zero_lt_one.trans_le hH.1
    unfold Cubic.Feed.Scalar.markPrice Cubic.Feed.Scalar.startPrice
    positivity
  refine u₁.full_rows d.fit d.small hK₀ hU hprob hi hx hs hn hn₀ ha hl fr hf hg' hsp
    he₁ hm hlaw hend ?_ ?_
  · intro y q₀ hy₀ hy
    exact (hprob.axis_row (hu:=d.small) d.fit hlaw hi hx fr q₀ hy hs hL hmass hsl hj' hM ho hm hn₀
      he₁ hms hy₀ (by nlinarith only [q.beta,g.pos,hy]) hj₀ hd hk h₀ he₀ hR hN₀ hc hfl hd₀ he
      hfold hang hn ha hl hf).kinetic_small (d.fit.pos (Nat.zero_le _)) hL hs.le
      (Real.rpow_le_one_of_one_le_of_nonpos d.fit.positive.le (by linarith only [hd₀]))
  exact hprob.marked_until d.fit hn d.small hi hx hs hL hmass hsl hj' hM hn₀ ha hl fr hf
    he₁ he₀ he hm hR hN₀ hc hlaw hbase hkin hband hK hH hKH hN hk₁ hk₂ herr

end Board
end Gauge
end Critical.Shield.Method.Vary
