import Critical.TransitSeedMeasure
import Critical.ReadoutLine

noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Modes Readout Filter Set
open scoped FixedMass
local instance transitSeedAverageInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

open Critical.Budget
namespace View
variable {β N Z : ℝ} (q : Plan β)

variable {q} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {L B x τ : ℝ} {n : ℕ} {p : Record.Point N L}
  {r : Mesh q.setup N τ}
  {hn : 0 < (n:ℝ)} {f : Paint (Ω × ℝ)}


attribute [local instance] Critical.fourier_separable

/-- The measured damped resolvent, written without a choice of a gap certificate. -/
def observed (A : Hamiltonian) (H : RealAxis.HeatSymbol) (Z : ℝ) : Operator :=
  let s := a*Z
  let G := resolved (H.screened s A)
  let V := -(H.F s * (G - H.shortGreen s)*H.F s)
  resolved (RealAxis.damp (H.D + V.toLinearMap.comp UnitTorusDomain.subtype)
    (Complex.I * (Real.exp (-5*(tau a*Z)):ℂ)))

private theorem unique {A : Hamiltonian} {R : Operator} (h : IsDomainInverse A R) :
    resolved A = R := by
  have he : ∃ S, IsDomainInverse A S := ⟨R,h⟩
  rw [resolved,dif_pos he,he.choose_spec.unique h]

private theorem observed_eq {D ξ c : ℝ} {b : Record.Band φ W N D ξ c} {j : ℕ}
    (y : b.Heat j (a*Z)) (ht : ξ*N = tau a*Z) (ω : Ω × ℝ) :
    observed ((b.atLayer j).A ω) y.symbol Z = (y.z ω).DH := by
  unfold observed
  dsimp only
  rw [unique (y.inverse ω),← y.principal,← ht]
  exact unique (y.H.atDamping_spec _ (Real.exp_pos _) ω)

theorem Tested.average (h : Tested W φ q B Z p r hn f x) {g : Fourier → ℝ}
    (hg : RealAxis.Controlled Z g) :
    h.anchor.average g =
      ∫ ω, g (realPart (kernel16 (observed
        (((f.flow r hn).layer (Seed.sample φ W B p.i p.c p.kinetic) (index r Z)).start.A ω)
        (Readout.reference p) Z))) ∂(normalProduct P : Measure (Ω × ℝ)) := by
  let y := h.observation
  letI := y.physical.space
  have hr := realPart_lipschitz.continuous
  have hr' : Continuous (fun z => g (realPart z)) := hg.continuous.comp hr
  change (∫ z, g z ∂(y.physical.damped : Measure Fourier)) = _
  rw [RealAxis.Return.damped,ProbabilityMeasure.toMeasure_map,
    integral_map hr.measurable.aemeasurable hg.continuous.aestronglyMeasurable,
    RealAxis.Return.complexDamped,ProbabilityMeasure.toMeasure_map,
    integral_map y.physical.my.aemeasurable hr'.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change g (realPart (kernel16 (y.heat.z ω).DH)) =
    g (realPart (kernel16 (observed ((h.band.atLayer y.m).A ω) y.heat.symbol Z)))
  rw [observed_eq (Z := Z) y.heat (rate_eq h.charges.positive)]

end View
end Critical.Seed
