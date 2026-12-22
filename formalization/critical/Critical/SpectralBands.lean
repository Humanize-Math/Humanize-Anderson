import Critical.TraceHS
import Critical.Membership
import Critical.Construction
import Critical.CommonKernel

/-! Spectral inputs to the last step. The physical realization of the
kernel is constructed directly from the domain inverse. Only a trace
estimate, a Wegner estimate and high-energy counting enter each band. -/
noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped ENNReal FixedMass
namespace Critical
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Finite data at one physical operator, at the terminal or comparison
cutoff. U includes any auxiliary randomness of the construction. -/
structure TraceData (U : Type*) [MeasurableSpace U] (ν : Law) (B ξ a N : ℝ) where
  p : ProbabilityMeasure U
  X : U → Fourier
  measurable : Measurable X
  law : (p : Measure U).map X = (ν : Measure Fourier)
  tr : U → ℝ
  clip : Set U
  near : Set U
  C : ℝ
  W : ℝ
  g : ℝ
  β : ℝ
  pos : 0 ≤ C ∧ 0 ≤ W ∧ 0 ≤ β ∧ 0 < g
  small : 5*β+a ≤ ξ
  amplitude : g⁻¹ ≤ Real.exp (β*N)
  integrable : Integrable tr (p : Measure U)
  nonneg : ∀ᵐ ω ∂(p : Measure U), 0 ≤ tr ω
  trace : (∫ ω, tr ω ∂(p : Measure U)) ≤ C * Real.exp (4*β*N)
  clipping : (p : Measure U).real clip ≤ C * Real.exp (-a*N)
  wegner : (p : Measure U).real near ≤
    W * (Real.exp (-ξ*N) / g) * (∫ ω, tr ω ∂(p : Measure U)) + (p : Measure U).real clip
  spectrum : ∀ ω ∉ clip, ω ∉ near → ∃ s : TraceHS.Spectrum N (tr ω) C (X ω),
    ∀ i, Real.exp (-ξ*N) ≤ |s.eigen i|
  constants : 4 + 3*C*Real.exp 2 + C ≤ B ∧ 3*C+W*C ≤ B

theorem TraceData.rare {U : Type*} [MeasurableSpace U] {ν : Law} {B ξ a N : ℝ}
    (h : TraceData U ν B ξ a N) (hN : 0 ≤ N) (hξ : 0 ≤ ξ) :
    (ν : Measure Fourier).real {y | ¬Bands.HS B ξ N y} ≤ B * Real.exp (-a*N) := by
  rw [← h.law]
  exact TraceHS.law_bound hN h.pos.1 h.pos.2.1 hξ h.pos.2.2.1 h.small
    h.pos.2.2.2 h.amplitude h.X h.measurable h.tr h.clip h.near h.integrable h.nonneg
    h.trace h.clipping h.wegner h.spectrum h.constants.1 h.constants.2

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {X : Type*} [MetricSpace X] (e : X ≃ₜ Law)

structure SpectralBands (u t : ℝ) (U : Type*) [MeasurableSpace U] where
  lp : ∃ L : ℝ, 0 < L ∧ ∀ μ ν : Law, dist (e.symm μ) (e.symm ν) ≤
    L * levyProkhorovDist (μ : Measure Fourier) (ν : Measure Fourier)
  α : ℝ
  ξ : ℝ
  a : ℝ
  c : ℝ
  B : ℝ
  parameters : 0 < α ∧ 0 < ξ ∧ 0 < a ∧ 2 ≤ B ∧ 4*ξ < 2*t*α ∧ 32*α + a ≤ c
  last : Cutoff × ℝ → ℕ
  covers : ∀ m : ℝ, ∀ᶠ z in window φ W u (𝓝 m), z.1.length ≤ 2*scale (last z)
  terminal : ∀ m : ℝ, ∀ᶠ z in window φ W u (𝓝 m),
    Nonempty (TraceData (Ω × ℝ) (actual φ W z) B ξ a (scale (last z)))
  comparison : ∀ m : ℝ, ∀ᶠ j in atTop, ∀ᶠ z in window φ W u (𝓝 m),
    ∀ k ∈ Finset.Ico j (last z), ∃ ν : Law,
      dist (e.symm (actual φ W z)) (e.symm ν) ≤ B * Real.exp (-c*scale k) ∧
      Nonempty (TraceData U ν B ξ a (scale k))

namespace SpectralBands
variable {φ W e} {u t : ℝ} {U : Type*} [MeasurableSpace U] (h : SpectralBands φ W e u t U)

theorem diverges (m : ℝ) : Tendsto h.last (window φ W u (𝓝 m)) atTop := by
  have hw := (window_spec φ W).mp (show Tendsto id (window φ W u (𝓝 m))
    (window φ W u (𝓝 m)) from tendsto_id)
  have hl : Tendsto (fun z : Cutoff × ℝ => z.1.length) (window φ W u (𝓝 m)) atTop :=
    Cutoff.length_tendsto.comp hw.1
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [h.covers m, hl.eventually (eventually_gt_atTop (2 * scale j))] with z hz hz'
  by_contra! hsmall
  linarith [scale_mono hsmall.le]

def estimates (ht : 0 < t) (hBL : BLControl e) : BandEstimates φ W e u t where
  realization := physicalRealization φ W ht
  BL := hBL
  lp := h.lp
  α := h.α
  ξ := h.ξ
  a := h.a
  c := h.c
  C := h.B
  alpha_pos := h.parameters.1
  xi_pos := h.parameters.2.1
  rate_pos := h.parameters.2.2.1
  constant := h.parameters.2.2.2.1
  margin := h.parameters.2.2.2.2.1
  cost := h.parameters.2.2.2.2.2
  last := h.last
  diverges := h.diverges
  terminal m := by
    have hu := ((scale_exp_tendsto h.parameters.2.2.1).comp (h.diverges m)).const_mul h.B
    rw [mul_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [h.terminal m] with z hz
    have hk := hz.some.rare (scale_pos _).le h.parameters.2.1.le
    rw [actual,physicalLaw,ProbabilityMeasure.toMeasure_map,Measure.real,
      Measure.map_apply (kernel_measurable φ W _ _) (TraceHS.hs_failure_open _ _ _).measurableSet] at hk
    exact hk
  comparison m := by
    filter_upwards [h.comparison m] with n hn
    filter_upwards [hn] with z hz
    intro j hj
    obtain ⟨ν,hν,⟨hs⟩⟩ := hz j hj
    exact ⟨ν,hν,hs.rare (scale_pos _).le h.parameters.2.1.le⟩
end SpectralBands

end Critical
