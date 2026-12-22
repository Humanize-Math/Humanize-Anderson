import Critical.SpatialFace
import Critical.SpatialReset

/-! The two terminal screening symbols share all estimates below the
initial observation. Only their top scale bounds are different. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}

variable {J : ℝ}

def ResponseHistory (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J A : ℝ)
    (F : Contact (Space Ω) β → Space Ω → UnitTorusL2) : Prop :=
  ∃ κ E C H : ℝ, 0 ≤ κ ∧ 0 ≤ E ∧
    ∀ᶠ M : ℝ in atTop, ∀ (s : Method.Vary.Gauge W φ m B M) {x : Trajectory.Body} {j : ℕ} {t : ℝ},
      Trajectory.Body.Safe β J M x → Face (s.sample x) t j → Method.priorSafe (s.sample x) P j →
      Method.nearCap (s.sample x) P (A*(s.sample x).i.variance)
        (coupling (s.sample x).i.strength (s.sample x).i.ε) j t →
      ∀ y : Contact (Space Ω) β, Solution (s.sample x) j t y →
        ∃ D, MeasurableSet D ∧ (Method.supply P).real D ≤ Real.exp (-8*M) ∧
          ∀ z ∉ D, History (F y z) (s.sample x).τ β M κ E C H

theorem Scarce.reads (h : Scarce W₀ φ m B J A)
    (F : Contact (Space Ω) β → Space Ω → UnitTorusL2)
    (top : ∃ ξ E : ℝ, 0 < ξ ∧ 0 ≤ E ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (y : Contact (Space Ω) β) (z : Space Ω),
      y.a = matrixHeat G hG → y.S = w^2 → Prepared (y.b.V z) w Method.heatCost →
      Top y.b z (F y z) w ξ E) :
    ResponseHistory W₀ φ m B J A F := by
  obtain ⟨ξ,E,hi,hE,hT⟩ := top
  obtain ⟨c,hc,hs⟩ := h
  obtain ⟨o,ho⟩ := optics_at (Space Ω) q.beta hc
  obtain ⟨p⟩ := threshold o q ξ
  obtain ⟨H,hH⟩ := hs (o.κ/6) o.γ p.d p.K (div_pos o.hk (by norm_num))
    o.hγ ho p.positive p.unit p.large
  refine ⟨o.ξ,initialCost o E ξ,2*gain o ξ,H*priceFactor o q ξ,
    o.hi.le,initial_nn o q.beta hE ξ,?_⟩
  filter_upwards [hH,modest o q ξ H,face_small q.beta] with M hm hr hsm
  intro s x j t hx hf hp hu y hy
  obtain ⟨hτ,hf',G,hG,h⟩ := face_data s hx hf hy hsm
  have hh : Modest o q ξ H (ticks (s.sample x)) := by
    rw [ticks,s.at_length]
    exact hr
  refine h.histories p (s.at_length x) hτ hh hi.le hE (F y) ?_ (hm s hx hf hp hu)
  intro z
  have hw := h.small.shrink h.pos (by linarith only [h.pos])
  rw [← hf'.phase]
  exact hT h.pos hw.unit hw.pi hG y z (hf'.symbol.trans h.symbol) hf'.time (hf'.ready z)

theorem Scarce.fixed (h : Scarce W₀ φ m B J A) :
    Reset.FixedControl W₀ φ m B J A :=
  h.reads Contact.fixedResponse (top_fixed q.beta (by unfold Method.heatCost; positivity))

theorem Scarce.physical (h : Scarce W₀ φ m B J A) :
    Reset.Control W₀ φ m B J A :=
  h.reads Contact.response (top_physical q.beta (by unfold Method.heatCost; positivity))

end Critical.Shield.Spatial
