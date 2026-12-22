import Critical.TransitArcLoopInitial
import Critical.TransitArcLoopReads


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcLoopFirstInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local notation "a₀" => Readout.reference h.data
local notation "H₀" => Tangent.Origin.root N
open Cubic.Feed (Wide meanSize tangentSize pairSize)



open Cubic.Warm
open Cubic.Feed (duoScale Low)
open LinearFlow.Meter (metricSymbol)

open Cubic.Feed (contrast gap factor packet limitAt)

theorem Evidence.first {V : Cubic.Channels (ℕ → Ω)} (e : Evidence law₀ V (radiusTime y) N σ)
    (hu : radiusTime y ≤ 1/16) (hn : Wide N) (hs : 0 ≤ σ) {k : Grid 4} (hk : Low k)
    (a : RealAxis.HeatSymbol) (l : Grid 4) :
    ‖contrast law₀ a y V (metricSymbol (Tangent.Match.project (Cubic.paired law₀ V)) k) k l‖ ≤
      limitAt N (packet N σ) y y l/4 := by
  let d : ℂ := metricSymbol (Tangent.Match.project (Cubic.paired law₀ V)) k
  let s := radiusTime y
  have hp : 0 < s := Alarm.Mass.pos y
  have hN := zero_lt_one.trans_le hn.1
  have hd : ‖d‖ ≤ (H₀)^14*σ := e.trace hu hn hs hk
  obtain ⟨U,hh,hv,hc,hq,_⟩ := e
  have h₀ : ‖Cubic.Feed.marked law₀ (slots s V) 0 l‖ ≤ σ/(H₀)^39 := by
    rw [← show bands U = slots s V from hv]
    have hh₁ : 0 < H₀ := by linarith only [hn.2.1]
    have hx : 0 ≤ Cubic.allowanceScale N * (1/Real.sqrt N) * duoScale N σ := by
      unfold Cubic.allowanceScale duoScale
      positivity
    exact (Cubic.Warm.read_bound hx ((hh.couple hh (0,l) (l,0)).trans hc.second')).trans
      (hn.initial_duo_price hs)
  have he : ‖angular (fun i => Cubic.Feed.marked law₀ (slots s V) i l) k‖ ≤
      2048*(s*(σ/(H₀)^39)) := by
    rw [← show bands U = slots s V from hv]
    refine (second_duo hh hp hk l).trans (mul_le_mul_of_nonneg_left
      (hq.trans (mul_le_mul_of_nonneg_left ?_ hp.le)) (by norm_num))
    have ht := hn.initial_duo_price hs
    have hr : 0 < H₀ := by linarith only [hn.2.1]
    linarith only [ht,show 0 ≤ σ/(H₀)^39 by positivity]
  have hx := undo_pair hp.le hu hk h₀ he
  have hr : 0 < H₀ := by linarith only [hn.2.1]
  have hm := (hc.small_lines hh hv hn hs a k l).2.1
  have hf : Cubic.damping s l * ‖2*Cubic.Feed.factor a y*d*Cubic.Feed.C law₀ V l‖ ≤
      2*(2*s)*((H₀)^14*σ)*(1/(H₀)^99) := by
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,mul_left_comm]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (Cubic.Feed.factor_norm a y)
      zero_le_two) hd (norm_nonneg _) (by positivity)) hm
      (mul_nonneg (Cubic.damping_pos _ _).le (norm_nonneg _)) (by positivity)
  have ht : contrast law₀ a y V d k l =
      angular (fun i => Cubic.Feed.marked law₀ V i l) k + 2*Cubic.Feed.factor a y*d*Cubic.Feed.C law₀ V l := by
    unfold contrast Cubic.Feed.gap angular Cubic.Feed.marked
    ring
  apply Cubic.Feed.limit_first hN hs
  rw [ht]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Cubic.damping_pos _ _).le).trans ?_
  rw [mul_add]
  exact (add_le_add hx hf).trans (Cubic.Feed.initial_budget hn.2.1 hs hp.le)

end Room
end Gauge
end Critical.Shield.Method.Vary
