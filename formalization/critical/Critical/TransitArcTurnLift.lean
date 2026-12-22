import Critical.TransitArcTurnSide
import Critical.TransitArcLoopEvidence
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcTurnLiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Cubic.Warm
open Cubic.Feed (duoScale Wide ZeroTest tangentSize)
local notation "Input" => ℝ × State × State
local notation "Op" => UnitTorusOperator
variable {U : (ℕ → Ω) → Op} {p₀ : Shot.MotionData g U} {c₀ d₀ f : ℝ}


variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual
local notation "η₁" => (1/100000000 : ℝ)



def SideLift (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R f d₀ N : ℝ) : Prop :=
  ∀ {M θ : ℝ} {g : Gauge W φ m B M} {x : State} {u σ : ℝ},
    Fit N M θ → MeanPath.Interior (g.sample x) P R u → Trajectory.Body.Safe β J M x →
    ∀ (h : g.Room (-M,x,0)), (∀ᶠ u in 𝓝 (-M,x,(0:State)), g.Room u) → 0 ≤ σ →
    ∀ (s₀ : ℝ) (X : Bloc) {j : ℕ} (hj : j < g.grid.k) {y : ℝ} (hy : y ∈ g.grid.arc j),
      -M ≤ y → y < -β*M → h.DuoProbe hj.le hy (forward s₀ x.2.1 X) N σ f d₀ →
      Cubic.Warm.Side law₀ (h.heatedForm hj.le hy (forward s₀ x.2.1 X)) (radiusTime y) N σ

theorem turn_side_lift {D c : ℝ}
    (ho : ∀ᶠ N in atTop, DuoOrdinary W φ m B J R D c N)
    (_hD : 1 ≤ D) (hc : 0 < c) (hf : 0 < f) (hd : 0 ≤ d₀) :
    ∀ᶠ N in atTop, SideLift W φ m B J R f d₀ N := by
  obtain ⟨K,hK⟩ := Cubic.Warm.ledger
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp (RawMotion.travel_all W φ m B)
  have he := Cubic.Warm.covered (lt_min hc hf) (hd.trans (le_max_right D _))
  filter_upwards [ho,hK,he,Cubic.Feed.wide,eventually_ge_atTop A₀,
    eventually_ge_atTop (4*φ.radius)] with N hm hk hr hn ht hφ
  intro M θ g x u σ p hi hx h hw hs s₀ X j hj y hy hl hu hp
  obtain ⟨Γ,I,hΓ,n,d,c₁,hw₁⟩ := hp
  have ha : h.data.i.ε * φ.radius < 1 / 2 := by
    have hh : h.data.i.ε = Real.exp (-(-(-M))) := record_scale h.pos x
    rw [hh,neg_neg,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [hn.1,hφ,p.low,Real.add_one_le_exp M]
  obtain ⟨b,hb,_⟩ := h₀ M (ht.trans p.low) h ha d hj.le hy
  have hI : Cubic.Warm.Interval N η₁ (min c f) (max D d₀) (radiusTime y) K := by
    refine ⟨hk,hr le_rfl,?_,?_⟩
    · exact pow_le_one₀ (Real.exp_pos y).le (Real.exp_le_one_iff.mpr
        (hu.le.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) g.pos.le)))
    rw [radiusTime,← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by push_cast;linarith only [p.high,hl,hn.1])
  have hg : 0 ≤ max D d₀ := hd.trans (le_max_right _ _)
  let v := forward s₀ x.2.1 X
  have hp₀ := zero_lt_one.trans_le hn.1
  have hp₁ : 0 ≤ 1/Real.sqrt N := by positivity
  have hp₂ : 0 ≤ duoScale N σ := mul_nonneg (by positivity) hs
  have ha₁ := hI.area (hw₁.openings hn.1 (min_le_right _ _) (le_max_right _ _) hg
    (hm p hi hx h hj hy hl hu (by norm_num) (min_le_left _ _) (le_max_left _ _)
      (d.response j) c₁ v))
  have hs₀ := hI.positive
  have hh := ha₁.separated hk.wide hs₀ hk.wide hp₁ hp₂
    (show 104 * Cubic.Warm.reach N ^ 4 ≤ massFactor (Cubic.Warm.reach N) from le_rfl)
  have he := (hh.costs hk.wide hs₀ hk.wide hp₁ hp₂ ha₁.strip le_rfl).side hn.1 hk.wide hs hs₀
  have hc' := h.form_calibrated (d.response j) c₁ hw hj.le hy v
  have h₀ (a) := (hc' a).value
  have h₂ (a b) := (hc' a).second hb (hc' b)
  have h₃ (a b c) := (hc' a).third hb (hc' b) (hc' c)
  change Cubic.Warm.Side law₀ (h.heatedForm hj.le hy v) (radiusTime y) N σ
  constructor
  · intro p q
    simpa only [raw₂,h₀] using he.plain p q
  · intro p q
    unfold pulse₂
    rw [h₂]
    exact he.pair p q
  · intro p q z
    unfold pulse₃
    rw [h₃]
    exact he.triple p q z

end Room
end Gauge
end Critical.Shield.Method.Vary
