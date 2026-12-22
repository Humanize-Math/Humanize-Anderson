import Critical.LocalParam
import Critical.ExtraLift

/-! A signed test under a refreshed coupling. Disintegration is
the very same one used for the absolute trace cost. -/
noncomputable section
namespace Critical.Shield.Parametrization
open PAM4D FixedMass MeasureTheory Readout Filter ProbabilityTheory
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 510000

variable {Z S : Type} [MeasurableSpace Z] [MeasurableSpace S]
    {ρ : Measure Z} (p : Parametrization ρ)
local instance latephsite2Space : MeasurableSpace p.X := p.space

theorem signed {η : ProbabilityMeasure S} (π : p.X × ℝ → S)
    (hm : Measurable π) (hl : p.ν.map π = (η : Measure S))
    (F : Z → ℝ) (G : S → ℝ) (A M err cost : ℝ)
    (hf : Measurable F) (hn : 0 ≤ M) (hc : ∀ z, |F z| ≤ M)
    (hs : cost = ∫ z, F z ∂ρ) (ht : p.paid M err)
    (hg : ∀ᵐ z ∂p.ν, z ∉ p.bad →
      Nonempty (ExtraLift.Collar (fun u => |F (p.read (z.1,u))|) z.2 p.h (G (π z)) A)) :
    Nonempty (ExtraLift.Site η cost G A err) := by
  refine ⟨{
    X := p.X
    μ := p.μ
    finite := p.finite
    P := p.P
    ν := ⟨p.ν,p.probability⟩
    joint := p.joint
    density_measurable := p.density_measurable
    density_nonneg := p.density_nonneg
    n := p.n
    filtration := p.filtration
    Y := p.Y
    U := p.U
    B := p.B
    increments := p.increments
    variance := p.variance
    primitive := p.primitive
    π := π
    map_measurable := hm
    push := hl
    J := fun x t => F (p.read (x,t))
    bad := p.bad
    M := M
    h := p.h
    D := p.A
    L := p.L
    positive := p.positive
    nonnegative := hn
    size := p.size
    cutoff := p.cutoff
    threshold := p.threshold
    measurable := hf.comp p.measurable
    crude := fun _ _ => hc _
    source := ?_
    exception := p.exception
    good := hg
    total := ht }⟩
  refine hs.trans ?_
  conv_lhs => rw [← p.law]
  exact integral_map p.measurable.aemeasurable hf.aestronglyMeasurable

end Critical.Shield.Parametrization
