import Critical.SpatialRestartOrbitTrial
import Critical.SpatialRestartOrbitPrefix

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitReadyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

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


variable {H K₀ A₀ : ℝ}

variable {w : Fast} {P₀ : ℝ}

theorem RotatingArc.ready {h : g.Room (-M,b r,0)}
    (d : h.RotatingArc (arcDirection b r l (σ • L)) L y N σ f d₀ K₀ A₀)
    (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample (b r)) P R u) (hx : Trajectory.Body.Safe β J M (b r))
    (he : EvidenceLift W φ m B J R f d₀ N) (hs : 0 < σ)
    (hm : MovingProbes m)
    (hn₀ : Wide N) (he₀ : Cubic.Feed.Early (β/4) M)
    (hR : 0 ≤ R) (hN : 320*R ≤ Tangent.Origin.root N)
    (hc : g.TerminalControl (b r) (arcDirection b r l (σ • L)) (Real.exp (β/2*M)*σ))
    (q₁ : g.Shot (endTime)) (hl : BackLaw W φ m B f d₀ M) (fr : g.FreeLevel (b r))
    (hL : ‖L‖ ≤ 1) (hmass : cellMassSpeed M N J σ b r)
    (hsl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hj : J ≤ M) (hM : 800 ≤ M)
    (hbase : ScalarAtBase W φ m B J N hb) (ha : ‖kinetic (b r)‖ ≤ Meter.radius)
    (hband : N*(b r).2.1^2 ∈ Icc (2:ℝ) 64)
    (hH : Meter.LeadingBounds H) (hV : Meter.LeadingBounds P₀) (h₁ : 2*P₀ ≤ β*H)
    (hₙ : 6*H ≤ Tangent.Origin.root N^2) (hy : -M/100 ≤ y) (hy' : y ≤ -(2*β)*M)
    (q₀ : g.Shot y) (h₂ : Cubic.Feed.Early β M)
    (htp : TurnPrices W φ m B J R f d₀ N) (htl : TurnLaw W φ m B f d₀ M) (hf₀ : 0 < f)
    (hk : H ≤ K) (hk' : 102401 ≤ K) (hp : 8*K^6 ≤ Tangent.Origin.root N) (hd : δ < 1/200)
    (hw₀ : Meter.scalarClock N (kinetic (b r)) L ((b r).2.1^2) (2*(b r).2.1*l/σ) * (N*σ) =
      w.1) :
    h.RotatingArcTrial (arcDirection b r l (σ • L)) L w y N σ δ H f d₀ K₀ A₀ := by
  obtain ⟨θ,p₁,hcv,hband₀⟩ := d
  let v := arcDirection b r l (σ • L)
  have hh : h.data.g = (b r).2.1 := (values h.pos (b r) h.inside).2.1
  have hg : 0 < (b r).2.1 := h.data.g_positive.trans_eq hh
  have hg' : ‖(b r).2.1‖ ≤ 1 := by
    have hu := (h.plate_strength (plate_at_base hx) p₁).2.1
    rw [hh] at hu
    have hu' := hu.trans ((div_le_one g.pos).mpr (by linarith only [hM]))
    rw [Real.norm_eq_abs,abs_of_pos hg]
    nlinarith only [hu',sq_nonneg ((b r).2.1-1)]
  have he' : M ≤ Real.exp M := by linarith only [Real.add_one_le_exp M]
  have hsp := jet_speed p₁ hmass hs hL hsl (hj.trans he') (hM.trans he')
  have hband₁ : h.RotatingArcBand v L y N σ H f d₀ K₀ A₀ :=
    ⟨θ,p₁,hcv,hcv.rotating_variance fr.around p₁ hn hb hi hx hs hy' q₀ hn₀
      htp htl fr hf₀ hg' hsp h₂ q₁ hm hy hbase ha hband hV hH.1 h₁ hₙ hband₀⟩
  exact hband₁.trial hn hb hi hx he hs hm hn₀ he₀ hR hN hc q₁ hl fr hL hmass hsl hj hM
    hbase ha hband hH le_rfl hH.1 hk hk' hp hd hw₀

end Room
end Gauge
end Critical.Shield.Method.Vary

