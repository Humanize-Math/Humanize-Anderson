import Critical.HeatProbe
import Critical.ShortPrice
import Critical.ShortData

/-! Section 13 at the recorded point. Choose the coefficient of the
characteristic-function defect from the leading variance, then let the
cutoff grow. All comparison constants precede the choice of N. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Modes ShortTest
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1600000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)

def LocalTests : Prop :=
  ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (m : ℝ),
    Tendsto i atTop (Cutoff.approach u) → Tendsto a atTop (𝓝 m) →
    ∃ (r ξ : ℝ) (v : BandLimits ξ) (hr : 0 < r)
      (l : Loss) (δ B K b₀ : ℝ),
      18*r < (q.rate/2)/2 ∧ r < 1 ∧ 50*v.β < r ∧ ξ ≤ r ∧
      0 < δ ∧ 0 < K ∧ 0 < b₀ ∧ ∀ᶠ j in atTop,
        ∀ᶠ n in atTop, let z := q.testPoint (i n) (a n) j
        ∃ layers : (q.point j z).Layers φ W v.C v.β,
          ∀ hp : Record.Parameters φ W (q.point j z) v.β v.a,
            Nonempty (LocalData (q.band φ W v j z layers hp)
              ((dyadicHeat hr j).translates z) l δ B K b₀)

variable {q φ W u}

theorem LocalTests.heat (h : q.LocalTests φ W u) : q.HeatShort φ W u := by
  intro i a m hi ha
  obtain ⟨r,ξ,v,hr,l,δ,B,K,b₀,hs,hr',ht,hx,hd,hK,hb,hj⟩ := h i a m hi ha
  let d := Third.coefficient*b₀^2/2
  have hp : 0 < d := half_pos (mul_pos Third.coefficient_pos (sq_pos_of_pos hb))
  have hi₀ := l.eventual_amount (C := v.C) (β := v.β) (v := v.β) (t := 20*v.β)
    (b := -(100*v.β)) (by linarith only [v.positive]) (by linarith only [v.positive])
  have hi₁ := PositiveEnd.eventual_cost v.positive δ B hd
  have hi₂ := eventual_price v.positive v.tail hp ht hr' hx v.C v.D heatC heatB heatB_nonneg
  have hi₃ := Third.eventual_estimate.{0} hK hb
  refine ⟨r,d,ξ,v,hr,hs,hp,?_⟩
  filter_upwards [hj,scale_tendsto.eventually hi₀,scale_tendsto.eventually hi₁,
    scale_tendsto.eventually hi₂,scale_tendsto.eventually hi₃] with j hj' h₀ h₁ h₂ h₃
  filter_upwards [hj'] with n hn
  let z := q.testPoint (i n) (a n) j
  obtain ⟨layers,hdata⟩ := hn
  refine ⟨layers,?_⟩
  intro hm
  let b := q.band φ W v j z layers hm
  let o : LocalData b ((dyadicHeat hr j).translates z) l δ B K b₀ := (hdata hm).some
  obtain ⟨terms,moment,fifth⟩ := h₃ o.terms
  have hcost : PositiveEnd.allowance b ≤ Real.exp (100*v.β*scale j) := by
    rw [PositiveEnd.allowance,o.gap,o.kinetic]
    exact h₁ _ b.layers.hD b.layers.last
  rw [neg_neg,← neg_mul] at h₀
  refine ⟨{
    Y := o.Y
    shift := o.shift
    H := Real.exp (100*v.β*scale j)
    run := o.run ?_
    evolution := o.evolution
    covariance := o.covariance
    changed := o.changed
    changed_meas := o.measurable
    unchanged := o.unchanged
    budget := h₂ _ _ _ le_rfl hcost o.rare
    measurable := o.terms.measurableY
    terms := terms.some
    moment := moment
    centered := o.terms.centered
    fifth := fifth }⟩
  exact h₀

end Critical.Trajectory.Chart
