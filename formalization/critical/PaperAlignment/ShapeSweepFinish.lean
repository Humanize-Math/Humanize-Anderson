import PaperAlignment.ShapeSweepCombined
import PaperAlignment.ShapeSolveSlotFinal
import PaperAlignment.ShapeJumpGoal

/-! Synchronizing the four derivative estimates.
For a given window, the jump estimate has both an ordinary and a stronger
conclusion. The moving terms use the stronger one. Its estimates for earlier
times also pay for the uniform rows on the same board. -/
noncomputable section
namespace Critical.Shape.Sweep
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
open Shield Shield.Method Shield.Method.Vary ShapeGauges Alarm
attribute [local instance] Critical.fourier_separable
local instance sweepFinishFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {P : ProbabilityMeasure Ω} {β B J K₀ : ℝ} {q : Seed.Plan β}

theorem finish_jobs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (family : Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hgauge : ∀ᶠ L in atTop, Nonempty (ShapeGauges W φ ψ m B L))
    (broad : Broad W φ ψ m B K₀)
    (hmoved : ∀ᶠ R in atTop, ∀ {τ : ℝ}, 0 < τ → τ ≤ 1/5000000000 →
      ∀ᶠ M in atTop, ∀ C K : ℝ, StrongJump W φ ψ m B J R C K τ M →
        Schedule W φ ψ m .moved B J R C K τ M 0 0)
    (hdrift : ∀ᶠ R in atTop, ∀ {τ : ℝ}, 0 < τ → τ ≤ 1/5000000000 →
      ∀ᶠ M in atTop, ∀ C K : ℝ, StrongJump W φ ψ m B J R C K τ M →
        Schedule W φ ψ m .drift B J R C K τ M 0 0)
    (hjump : ∀ᶠ R in atTop, ∀ {τ : ℝ}, 0 < τ → τ ≤ 1/5000000000 →
      ∀ᶠ M in atTop, ∀ C K : ℝ, StrongJump W φ ψ m B J R C K τ M ∧
        Schedule W φ ψ m .jump B J R C K τ M 0 0 ∧
        ∀ n r : ℕ, ViewJob W φ ψ m B J R C K τ M n r) :
    jobs W φ ψ m B J := by
  unfold jobs
  filter_upwards [hmoved,hdrift,hjump,scheduled_rows W φ ψ m hb family hT hh hδ hu hgauge broad J]
    with R hm hd hj hr
  filter_upwards with C
  filter_upwards with K
  filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
      (by norm_num : (0:ℝ) < 1/5000000000))] with τ hτ hτ'
  filter_upwards [hm hτ hτ'.le,hd hτ hτ'.le,hj hτ hτ'.le] with M hm hd hj
  obtain ⟨hs,hj',hv⟩ := hj C K
  exact ⟨hm C K hs,hd C K hs,hj',hr hτ hτ'.le hv⟩

/-- All short interpolations use a single small exponent. The size of the
clipping budget and the auxiliary screens can depend on the source mass. -/
theorem finish_comparison (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (u : ℝ)
    (hjobs : ∀ {β : ℝ} {q : Seed.Plan β} (m : Method q.setup) {B J K₀ : ℝ},
      0 < B → Family m → TalentiSharpSobolev4 → 103 < m.H → q.δ ≤ β → β ≤ 1/100000000 →
      (∀ᶠ L in atTop, Nonempty (ShapeGauges W φ ψ m B L)) →
      0 < J → Broad W φ ψ m B K₀ → jobs W φ ψ m B J) :
    BoundedComparison φ ψ W u := by
  apply Sweep.compare u
  intro t
  have hp : (0:ℝ) < 1/100000000 := by norm_num
  obtain ⟨B,q,m,J,δ,K₀,hb,hJ,hd,⟨d⟩,hh,_,hδ,broad,hprep⟩ :=
    (prepare_wide φ ψ W u t hp le_rfl).exists
  have hg : ∀ᶠ L in atTop, Nonempty (ShapeGauges W φ ψ m B L) := by
    obtain ⟨R,hR⟩ := hprep.exists
    filter_upwards [hR] with L ⟨F,_⟩
    exact ⟨F⟩
  have hw := hjobs m hb d FixedMass.talenti_sharp_sobolev_four hh hδ le_rfl hg hJ broad
  exact combined hb hJ hd d hh hδ le_rfl hprep hw

end Critical.Shape.Sweep
end
