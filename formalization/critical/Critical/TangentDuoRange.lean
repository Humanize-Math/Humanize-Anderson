import Critical.TangentDuoVariance
import Critical.TangentDuoStart
import Critical.TangentDuoAxes

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoRangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- The original samples supply the three scalar, kinetic and covariance
conditions of the simultaneous point estimate on the first mesh. -/
theorem early_axis (d : Board g (-M,b r,0) N θ M₀)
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
    (hc : g.TerminalControl (b r) (arcDirection b r l (σ • L)) (Real.exp (β/2*M)*σ))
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
      (r₀) (-(2*β)*M) N σ) :
    let X := readingVelocity (r₀) (b r).2.1 (arcDirection b r l (σ • L))
    let S := N^(1/50:ℝ)*σ
    d.physicalReadings.D 0 X ≤ S/2 →
    d.physicalReadings.F 0 X ≤ 2*p.slack S →
    (∀ i < p.J, d.physicalReadings.StationaryStep p X S i) →
    d.physicalReadings.Axis p X S := by
  intro X S hfirst horigin hsteps
  refine ⟨hp,hfirst,horigin,?_,hsteps,?_,?_,?_⟩
  · have hg := (hbase hi hx fr d.fit).positive
    have hg' : ‖(b r).2.1‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_of_pos hg]
      have hu : 64 ≤ N := by linarith only [hM,d.fit.high]
      nlinarith only [hband.2,mul_le_mul_of_nonneg_right hu (sq_nonneg (b r).2.1),
        sq_nonneg ((b r).2.1-1)]
    have he' : M ≤ Real.exp M := by linarith only [Real.add_one_le_exp M]
    have hsp := jet_speed d.fit hmass hs hL hsl (hj'.trans he') (hM.trans he')
    let q₁ := g.strip_shot (show -M ≤ -β*M by
      linarith only [g.pos,mul_le_mul_of_nonneg_right d.small g.pos.le]) le_rfl
    exact d.first_mesh_target hj hp hs.le hC
      (hprob.mass_until d.room d.fit hn d.small hi hx he hs hm hn₀ he₀ hR hN₀ hc q₁ hlaw fr hg' hsp)
  · intro i _
    rw [d.reading_fourth]
    exact TwoLoop.Return.Difference.Fourth.Thermal.limit_nonnegative _ (sq_nonneg _) _
  · apply d.early_kinetic hj hp hr hs.le hL hC hd₀
    intro y q₀ hy₀ hy
    exact hprob.axis_row (hu:=d.small) d.fit hlaw hi hx fr q₀ hy hs hL hmass hsl hj' hM ho hm hn₀ he₁ hms
      hy₀ (by nlinarith only [q.beta,g.pos,hy]) hj₀ hd hk h₀ he₀ hR hN₀ hc hfl hd₀ he hfold
      hang hn ha hl hf
  · have hq : 1 ≤ p.g*Real.sqrt N := by
      apply (sq_le_sq₀ zero_le_one (mul_nonneg p.coupling.le (Real.sqrt_nonneg N))).mp
      rw [mul_pow,Real.sq_sqrt (zero_le_one.trans d.fit.positive.le),hg]
      linarith only [hband.1]
    exact d.early_covariance hj hp hr hs hmark hρ hq
      (hprob.marked_until d.fit hn d.small hi hx hs hL hmass hsl hj' hM hn₀ ha hl fr hf
        he₁ he₀ he hm hR hN₀ hc hlaw hbase hkin hband hK hH hKH hN hk₁ hk₂ herr)

end Board
end Gauge
end Critical.Shield.Method.Vary

