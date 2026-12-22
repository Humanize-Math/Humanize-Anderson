import Critical.TransitArcScalarControl
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardPairsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Cubic.Feed (Low meanSize)
variable {rates : Contact.Rates} {tail : TailRange}



open TwoLoop.Physical
open Alarm.OffBall Alarm.OffBall.Collar Alarm.OffBall.Source Alarm.OffBall.Source.Scan
open Outer.Modulation Outer Outer.Residual Tangent.Even

theorem uniform_all_pairs
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (hb : 0 < B) (b : Family m) (hT : TalentiSharpSobolev4) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ J in atTop, ∀ᶠ N in atTop, PairModes W φ m B J R N K := by
  obtain ⟨D,_,h⟩ := uniform_pair_step W φ m 2 b.profiles b.moving hb
  refine ⟨zeroPairBudget (rateAt D),zeroPairBudget_nn _,?_⟩
  filter_upwards [large_height φ (rateAt D) q.beta (5*R/4)] with J hJ
  obtain ⟨c,hc,he⟩ := PointCut.complete_from W φ m 2 B J (rateAt D)
    b.profiles b.moving hT zero_lt_one
  let e : TailRange := ⟨1,1,c,zero_lt_one,zero_lt_one,hc⟩
  have hu : e.z ≤ 1 := le_rfl
  obtain ⟨_,_,hs⟩ := PointCut.small_from W φ m 2 B J e b.profiles b.moving
    (by norm_num) hb hu zero_lt_one
  obtain ⟨_,hp⟩ := he e hu le_rfl (hs _)
  have ht := PointCut.control_from (MeanPath.first W φ m 2 J _ b.profiles b.moving hb hu)
    hp (h J _ e (le_max_right _ _) hu)
  have hr : 5*R ≤ (rateAt D).height φ β J := by linarith only [hJ]
  exact pair_modes ht b hr


variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem uniform_scalar_controls
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (b : Family m) (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (hβ : β ≤ 1/100000000) {R : ℝ} (hR : 0 ≤ R) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ᶠ J in atTop, ∀ C ≥ (0:ℝ), ∀ f > (0:ℝ), f ≤ β/32 → ∀ d ≥ (0:ℝ),
    ∀ᶠ N in atTop, ∀ M ≥ N, Board.PathInputs W φ m B J R f d N M hβ →
      ScalarControl W φ m B J R f d C U N M hβ := by
  obtain ⟨U,hU,hp⟩ := uniform_all_pairs W φ m hB b hT R
  refine ⟨U,hU,?_⟩
  filter_upwards [scalar_windows W φ m b hB hT hβ hR,all_modes W φ m hB b hT R,
    trajectory_angles W φ m hB b hT R,hp] with J hw hm ha hp
  intro C hC f hf hf' d hd
  have hg := (tendsto_pow_atTop (show (20:ℕ) ≠ 0 by decide)).comp grows
  obtain ⟨T,hT'⟩ := eventually_atTop.1 Board.norm_kinetic_small
  filter_upwards [hw C hC f hf hf' d hd,hm,ha,hp,scalar_start_windows W φ m b B J hβ,
    hg.eventually (eventually_ge_atTop (4*C)),FlatBoard.terminal_log,eventually_ge_atTop T]
    with N hw hm ha hp hs ht hl hn M hM h
  exact ⟨hw M hM h,hs,hm.1,hm.2,ha,hU,hp,ht,hl,fun hx => hT' M (hn.trans hM) hx⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
