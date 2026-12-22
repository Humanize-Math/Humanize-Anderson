import PaperAlignment.CommonForcing
import Critical.SpatialRead

/-! Uniform control of the two responses to the actual off-diagonal
kernel sources, using the scarce-set theorem at a physical face. -/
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

open MatrixSmoothing
variable {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

def heatResponse (y : Contact (Space Ω) β) (hσ : 0 < σ) (hu : σ ≤ 1)
    (x : UnitTorus) (z : Space Ω) :=
  y.G z (legSource y.a hσ hu y.positive x)

theorem Scarce.heat_estimates (h : Scarce W₀ φ m B J A) :
    ∀ᶠ M : ℝ in atTop, ∀ (s : Method.Vary.Gauge W₀ φ m B M) {x : Trajectory.Body}
      {j : ℕ} {t : ℝ}, Trajectory.Body.Safe β J M x → Face (s.sample x) t j →
      Method.priorSafe (s.sample x) P j →
      Method.nearCap (s.sample x) P (A*(s.sample x).i.variance)
        (coupling (s.sample x).i.strength (s.sample x).i.ε) j t →
      ∀ y : Contact (Space Ω) β, Solution (s.sample x) j t y →
        ∀ x₀, Estimate (Method.supply P) (heatResponse y hσ hu x₀) (s.sample x).τ β M := by
  obtain ⟨ξ,E,hi,hE,hT⟩ := source_top (Ω := Ω) q.beta hσ hu
  obtain ⟨c,hc,hs⟩ := h
  obtain ⟨o,ho⟩ := optics_at (Space Ω) q.beta hc
  obtain ⟨p⟩ := threshold o q ξ
  obtain ⟨H,hH⟩ := hs (o.κ/6) o.γ p.d p.K (div_pos o.hk (by norm_num))
    o.hγ ho p.positive p.unit p.large
  filter_upwards [hH,modest o q ξ H,face_small q.beta,eventual_estimate q.beta o.hi.le
    (initial_nn o q.beta hE ξ) (H*priceFactor o q ξ) (2*gain o ξ)] with M hm hr hsm he
  intro s x j t hx hf hp hc y hy x₀
  obtain ⟨hτ,hf',G,hG,h⟩ := face_data s hx hf hy hsm
  have hh : Modest o q ξ H (ticks (s.sample x)) := by
    rw [ticks,s.at_length]
    exact hr
  refine he _ _ _ (h.histories p (s.at_length x) hτ hh hi.le hE
    (heatResponse y hσ hu x₀) ?_ (hm s hx hf hp hc))
  intro z
  have hw := h.small.shrink h.pos (by linarith only [h.pos])
  rw [←hf'.phase]
  exact hT hw hG y z (hf'.symbol.trans h.symbol) hf'.time (hf'.ready z) x₀

end Critical.Shield.Spatial
