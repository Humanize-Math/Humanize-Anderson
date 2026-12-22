import PaperAlignment.CommonAnchorSpread

/-! Pointwise envelopes for the measured kernel. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance commonAnchorEnvelopeUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance commonAnchorEnvelopeProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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


def AnchorEnveloped (P : ProbabilityMeasure Ω) {y : Contact (Space Ω) β} (v : Reference y)
    (hσ : 0 < σ) (hu : σ ≤ 1) (γ r M τ n : ℝ) (ht : 0 < τ) (hn : 0 < n)
    (x : UnitTorus) :=
  ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*M) ∧
    ∀ z ∉ E, ∀ᵐ a ∂ν, ‖Sync.heat ht hn (anchorField v hσ hu x z) a‖ ≤
      Real.exp (β*M/50)*shade γ r x a

def AnchorEnvelopeBound (P : ProbabilityMeasure Ω) (β : ℝ) (hσ : 0 < σ) (hu : σ ≤ 1)
    (γ M : ℝ) : Prop :=
  ∀ {y : Contact (Space Ω) β} {v : Reference y} {t τ n : ℝ} (ht : 0 < τ) (hn : 0 < n),
    PreparedEntry y t → Small (Real.exp t) →
    Real.exp (-6*M) ≤ τ → τ ≤ Real.exp t^2 → n ≤ M → τ/n^2 ≤ 1 →
    ∀ x, GoodRMS (Method.supply P) (anchorField v hσ hu x) τ β M →
      AnchorEnveloped P v hσ hu γ (Real.exp t) M τ n ht hn x

theorem anchor_envelope_bound (P : ProbabilityMeasure Ω) (hβ : 0 < β) (hb : β ≤ 1) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ M in atTop, AnchorEnvelopeBound P β hσ hu γ M := by
  obtain ⟨c,D,hc,hD,hf⟩ := anchor_far (Ω := Ω) hσ hu hβ
  obtain ⟨T,hT,h⟩ := Reset.heat_rms
  refine ⟨β*c/1000,by positivity,?_⟩
  filter_upwards [envelope_algebra hβ hb hc hD hT] with M hm
  intro y v t τ n ht hn hp hw he hi hn' hs x hr
  obtain ⟨E,hE,hp',h₀⟩ := hr
  obtain ⟨G,hG,ha,hS,hv⟩ := hp
  refine ⟨E,hE,hp',?_⟩
  intro z hz
  filter_upwards [hf hw hG y z v ha hS (hv z) ht hn hs hi x,
    h ht hn hs _ (h₀ z hz)] with a h₁ h₂
  exact hm hw.pos hw.unit he hn hn' (div_nonneg dist_nonneg hw.pos.le) h₂ h₁

end Critical.Shield.Spatial
