import PaperAlignment.ShortBand
import PaperAlignment.ShortDecay
import Critical.ShortRunShift
import Critical.ShortRunTimes

/-! The physical experiment provides both endpoint laws and the nuclear
bound. The exponential error is uniform over the indicated L¹/L² ball. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory ShortTest
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {c B L : ℝ} (d : LocalPlan c) (q : Plan d.s.β) (m : Method q.setup)

open Alarm PositiveEnd
variable [StandardBorelSpace Ω] [Nonempty Ω]

def ShortStatement {N D ξ α : ℝ} (e : Record.Band φ (Seed.copy W 0) N D ξ α)
    (b T C γ : ℝ) : Prop :=
  let w := Real.exp (-b*N)
  ∀ u : UnitTorusL2, ‖u‖ ≤ T →
  (∫ x, ‖u x‖ ∂(volume : Measure UnitTorus)) ≤ T*w^2 →
  ∀ f : ℝ → ℝ, (∀ x, |f x| ≤ 1) → (∀ x y, |f x-f y| ≤ |x-y|) →
    EntryError (law P) w u e.R (PositiveEnd.inverse e) f ≤ C*Real.exp (-γ*N)

theorem experiment_short (hm : MovingProbes m)
    {b : ℝ} (hb : 50*d.s.β < b) (hu : b ≤ 1) (T : ℝ) (B : ℝ) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ j in atTop, ∀ (p : Record.Point (scale j) L)
      (h : Available W φ d q m p B) (hv : RecordValid d q p)
      (ha : RecordBound W φ d q m p B)
      (r : Mesh q.setup (scale j) (micro (L+1) B p.i))
      (hp : Record.Parameters φ (Seed.copy W 0) p d.s.β d.s.β),
      ShortStatement W φ (experiment W φ d q m p h hv ha r hp) b T C γ := by
  have hc : 0 ≤ q.setup.C := by linarith only [q.setup.large]
  have hD : 0 ≤ (shortLimits d q).D := by
    refine le_trans ?_ (shortLimits d q).bound.1
    change 0 ≤ 4+3*q.setup.C*Real.exp 2+q.setup.C
    positivity
  refine ⟨comparisonConstant (T^2) q.setup.C (shortLimits d q).D,
    comparisonRate d.s.β b,by unfold comparisonConstant; positivity,rate_pos q.beta hb,?_⟩
  have h₀ := q.setup.loss.eventual_amount (C := q.setup.C) (β := d.s.β)
    (v := d.s.β) (t := 20*d.s.β) (b := -(100*d.s.β))
    (by linarith only [q.beta]) (by linarith only [q.beta])
  have h₁ := PositiveEnd.eventual_cost q.beta q.δ q.setup.potential q.pos
  have ht := Mesh.short_top (by linarith only [q.beta,hb] : d.s.β < b)
  filter_upwards [scale_tendsto.eventually h₀,scale_tendsto.eventually h₁,
    scale_tendsto.eventually ht] with j h₀ h₁ ht
  intro p h hv ha r hp
  let e := experiment W φ d q m p h hv ha r hp
  obtain ⟨k,l,_,hk,_⟩ := r.short_both h.layers.1.hl h.layers.1.hb hp.hn h.layers.1.low hu ht
  have he : Evolution e := (m.shortObservation W φ d q p h hv ha r hp (Real.exp_pos _) hk).evolution
  have hcov : TerminalCovariant e := (m.experiment_shift W φ d q p h hv ha r hp hm).terminal he
  have hcost : PositiveEnd.allowance e ≤ Real.exp (100*d.s.β*scale j) :=
    h₁ _ e.layers.hD e.layers.last
  rw [neg_neg,← neg_mul] at h₀
  have run : e.layers.Prefix (sigma e) e.layers.k (Real.exp (100*d.s.β*scale j)) := {
    pos := Real.exp_pos _
    stop := le_rfl
    v := e.β
    hv := e.hβ
    join := fun i hi ω => (he ω).choose.join i hi
    loss := q.setup.loss
    count := r.count
    small := h₀
    sites := m.experiment_sites W φ d q p h hv ha r hp (by linarith only [q.beta,hb,hu]) }
  let w := Real.exp (-b*scale j)
  intro u h₂ hL f hf hl
  exact (band_short e he hcov run (show 0 < w from Real.exp_pos _) u h₂ hL f hf hl).trans
    (comparison_decay q.beta hu hc hD (sq_nonneg T) (scale_pos j).le le_rfl hcost)

end Critical.Shield.Method
