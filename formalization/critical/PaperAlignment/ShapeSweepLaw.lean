import PaperAlignment.ShapeSweepInverse
import PaperAlignment.ShapeChordSample
import PaperAlignment.ShapePolygon

/-! Continuity of the actual inverse law along the full shape segment. -/
noncomputable section
namespace Critical.Shape
open Filter MeasureTheory Set PAM4D FixedMass TwoLoop.Return.FinitePart
open scoped Topology FixedMass
local instance sweepContinuityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 690000

theorem sample_mix (φ ψ : UnitTorusMollifier) {ε h : ℝ} (hε : 0 < ε) (hh : h ∈ Icc (0:ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) :
    ∀ᵐ ω ∂P, (mix φ ψ h).sample W ε ω = shapeNoise φ ψ W ε h ω := by
  unfold mix
  split_ifs with h₀ h₁
  · rw [le_antisymm h₀ hh.1]
    simp [shapeNoise]
  · rw [le_antisymm hh.2 h₁]
    simp [shapeNoise]
  exact sample_segment φ ψ hε hh W

end Critical.Shape

namespace Critical.Record.Point
open PAM4D FixedMass Readout MeasureTheory Modes Filter Shape
open scoped FixedMass Topology BoundedContinuousFunction
set_option maxHeartbeats 900000
variable {N L : ℝ} (p : ℕ → Point N L) (q : Point N L)
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (ψ : UnitTorusMollifier)
  {a : ℕ → ℝ} {h : ℝ}

theorem shape_original_tendsto (ha : ∀ n, a n ∈ Set.Icc (0:ℝ) 1) (hh : h ∈ Set.Icc (0:ℝ) 1)
    (ht : Tendsto a atTop (𝓝 h)) (hε : ∀ n, (p n).i.ε = q.i.ε)
    (hc : Tendsto (fun n => (p n).c) atTop (𝓝 q.c))
    (hg : Tendsto (fun n => (p n).g) atTop (𝓝 q.g))
    (hG : ∀ i j, Tendsto (fun n => (p n).G i j) atTop (𝓝 (q.G i j))) :
    ∀ᵐ ω ∂(P : Measure Ω),
      Tendsto (fun n => (p n).original (mix φ ψ (a n)) W ω) atTop (𝓝 (q.original (mix φ ψ h) W ω)) := by
  have hw : ∀ᵐ ω ∂(P : Measure Ω), Tendsto
      (fun n => (mix φ ψ (a n)).sample W q.i.ε ω) atTop
      (𝓝 ((mix φ ψ h).sample W q.i.ε ω)) := by
    filter_upwards [sample_mix φ ψ q.i.positive hh W,
      ae_all_iff.mpr fun n => sample_mix φ ψ q.i.positive (ha n) W] with ω hx hy
    simp_rw [hx,hy,shapeNoise]
    exact tendsto_const_nhds.add (ht.smul tendsto_const_nhds)
  filter_upwards [hw,q.original_inverse (mix φ ψ h) W,ae_all_iff.mpr fun n => (p n).original_inverse (mix φ ψ (a n)) W]
    with ω hw hq hp
  simp only [original,hε] at hp ⊢
  exact (kernel16_continuous.tendsto _).comp
    (shape_inverse_tendsto p q _ hw hc hg hG hp hq)

/-- The physical probability law varies continuously with the matrix,
mass and coupling when the mollification radius is kept fixed. -/
theorem shape_law_tendsto (ha : ∀ n, a n ∈ Set.Icc (0:ℝ) 1) (hh : h ∈ Set.Icc (0:ℝ) 1)
    (ht : Tendsto a atTop (𝓝 h)) (hε : ∀ n, (p n).i.ε = q.i.ε)
    (hc : Tendsto (fun n => (p n).c) atTop (𝓝 q.c))
    (hg : Tendsto (fun n => (p n).g) atTop (𝓝 q.g))
    (hG : ∀ i j, Tendsto (fun n => (p n).G i j) atTop (𝓝 (q.G i j))) :
    Tendsto (fun n => (p n).law (mix φ ψ (a n)) W) atTop (𝓝 (q.law (mix φ ψ h) W)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  have eq (z : Point N L) (φ : UnitTorusMollifier) : (∫ x, F x ∂(z.law φ W : Measure Fourier)) =
      ∫ ω, F (z.original φ W ω) ∂(P : Measure Ω) := by
    rw [← z.original_law φ W]
    exact integral_map (z.original_measurable φ W).aemeasurable
      F.continuous.measurable.aestronglyMeasurable
  simp only [eq]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖F‖)
    (.of_forall fun n => (F.continuous.measurable.comp
      ((p n).original_measurable (mix φ ψ (a n)) W)).aestronglyMeasurable)
    (.of_forall fun _ => .of_forall fun _ => F.norm_coe_le_norm _) (integrable_const _) ?_
  filter_upwards [shape_original_tendsto p q φ W ψ ha hh ht hε hc hg hG] with ω hω
  exact (F.continuous.tendsto _).comp hω

end Critical.Record.Point
