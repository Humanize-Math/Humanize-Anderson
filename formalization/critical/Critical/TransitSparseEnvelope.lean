import Critical.TransitSparseFading
import Critical.TransitSparseOutgoing

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance TransitSparseEnvelopeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance TransitSparseEnvelopeProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000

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


/-- The extra sample parameter allows the same statement on a larger
probability space, in particular on the restored tape. -/
def PulseEnvelope (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ)
    (t M c : ℝ) (Z : Type) [MeasurableSpace Z] :=
  ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*M) ∧
    ∀ (contact : Contact Z β) (z : Z) (z' : Space Ω),
      contact.b.A z = (a.pre j).A z' → contact.b.V z = (a.pre j).V z' →
      contact.a = a.a → contact.S = Real.exp t^2 →
      ∀ {τ n} (ht : 0 < τ) (hn : 0 < n), τ/n^2 ≤ 1 → n ≤ M →
        a.τ ≤ τ → Real.exp (-M/30) ≤ τ → τ ≤ Real.exp t^2 →
        ∀ x b : UnitTorus, ∀ᵐ u ∂ν, dist u b ≤ Real.exp t →
          ‖Sync.heat ht hn (contact.G z (heatAtom t x)) u‖ ≤
          Real.exp (-c*(dist b x/Real.exp t))*pulseBill β M E z'

theorem pulse_envelope (Z : Type) [MeasurableSpace Z] (q : Plan β)
    (hb : β ≤ 1) (o : Optic (Space Ω) β) :
    ∃ c ξ : ℝ, 0 < c ∧ 0 < ξ ∧ ∀ (p : Threshold o q ξ) (H : ℝ), ∀ᶠ M in atTop,
    ∀ {m : Method q.setup} {a : Course (Space Ω) m} {t : ℝ} {j : ℕ}
      {G : KineticMatrix} {hG : matrixCube G (1/8)},
      Channel a W₀ j (Real.exp t) M hG →
      a.i.length = M → Real.exp (-3*M) ≤ a.τ → a.r.t j/(ticks a)^2 ≤ Real.exp t^2 →
      Rare a W₀ j t (o.κ/6) o.γ p.d p.K H →
      PulseEnvelope a P j t M c Z := by
  obtain ⟨c,D,hc,hD,hf⟩ := heatAtom_far Z q.beta
  obtain ⟨ξ,A,hξ,hA,hu⟩ := heatAtom_top Z q.beta
  refine ⟨taper β c,ξ,by unfold taper; have := q.beta; positivity,hξ,?_⟩
  intro p H
  filter_upwards [modest o q ξ H,pulsePrice_small o q ξ A H,
    pulse_costs q.beta hc (mul_nonneg (by norm_num : (0:ℝ) ≤ 64) smoothing_nn) hD,
    eventually_ge_atTop (0:ℝ)] with M hm hp hs h₀
  intro m a t j G hG h hM he ht hh
  have hm' : Modest o q ξ H (ticks a) := by rwa [ticks,hM]
  obtain ⟨E,hE,hp',h₁⟩ := h.uniform_balls p hM he hm' hξ.le hA hh
  have hsmall := h.small.shrink h.pos (by linarith only [h.pos])
  refine ⟨E,hE,hp',?_⟩
  intro y z z' ha hv hy hS τ n hτ hn hσ hₙ hτ' hμ hi x b
  have hsymbol := hy.trans h.symbol
  have hpre : Prepared (y.b.V z) (Real.exp t) Method.heatCost := by
    rw [hv]
    exact h.ready z' ht
  have htop : Top (a.pre j) z' (y.G z (heatAtom t x)) (Real.exp t) ξ A := by
    have H := hu hsmall hG y z hsymbol hS hpre x
    exact ⟨H.dom,H.mass,by rw [← ha]; exact H.rhs⟩
  have h₂ := hs h.pos hsmall.unit hμ hn hₙ
  have h₃ : ∀ᵐ u ∂ν, z' ∉ E → ‖Sync.heat hτ hn (y.G z (heatAtom t x)) u‖ ≤
      Real.exp (β*M/700) := by
    by_cases hz : z' ∈ E
    · exact .of_forall fun _ h => (h hz).elim
    obtain ⟨d,h₁,h₂',H⟩ := h₁ z' hz _ htop τ hτ' hi
    filter_upwards [H.blurred (pulsePrice_nonneg o q ξ _ _ hA) hτ hn hσ h₁ h₂'] with u h₄
    exact fun _ => h₄.trans ((mul_le_mul_of_nonneg_left hp
      (mul_nonneg (mul_nonneg (by norm_num) smoothing_nn) (sq_nonneg _))).trans h₂.1)
  filter_upwards [hf hsmall hG y z hsymbol hS hpre hτ hn hσ hi x,h₃] with u hu' h₃'
  intro hd
  exact pulse_damping q.beta hb hc h₀ (div_nonneg dist_nonneg h.pos.le) h₃'
    (hu'.trans (h₂.2 x u b hd))

end Critical.Shield.Spatial
