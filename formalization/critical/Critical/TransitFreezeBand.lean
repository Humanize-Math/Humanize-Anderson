import Critical.TransitSeedAverage
import Critical.ReadoutLine

noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Modes Readout Filter Set
open scoped FixedMass
local instance transitFreezeBandInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

private theorem fixed_unique {A : Hamiltonian} {R : Operator} (h : IsDomainInverse A R) :
    resolved A = R := by
  have he : ∃ S, IsDomainInverse A S := ⟨R,h⟩
  rw [resolved,dif_pos he,he.choose_spec.unique h]

private theorem fixed_eq {D ξ c : ℝ} {b : Record.Band φ W N D ξ c} {j : ℕ}
    (y : b.Heat j (a*Z)) (ht : ξ*N = tau a*Z) (ω : Ω × ℝ) :
    observed ((b.atLayer j).A ω) y.symbol Z = (y.z ω).DH := by
  unfold observed
  dsimp only
  rw [fixed_unique (y.inverse ω),← y.principal,← ht]
  exact fixed_unique (y.H.atDamping_spec _ (Real.exp_pos _) ω)


namespace Tested
variable (h : Tested W φ q B Z p r hn f x)
  {H : KineticMatrix} (hH : matrixCube H (1/8))
  (hg : ∀ ω, (f.flow r hn).Geometry (Seed.sample φ W B p.i p.c p.kinetic) ω (matrixHeat H hH))

def fixed : h.band.Observation where
  m := index r Z
  s := a*Z
  J := H
  cube := hH
  rate := le_rfl
  log := h.charges.log
  radius := h.observation.radius
  distance := h.observation.distance
  atScale := by
    intro ω
    let l := f.flow r hn
    let b := Seed.sample φ W B p.i p.c p.kinetic
    refine ⟨l.prefixRun b ω h.principal
      (h.tape.clipped (point_mass p.size.length p.mass) p.kinetic ω)
      h.tape.good (hg ω) h.early.stop h.early.bound,rfl,?_⟩
    change layerTime (l.layer b) τ (index r Z) ≤
        RealAxis.HeatSymbol.time (a*Z) ∧
      RealAxis.HeatSymbol.time (a*Z) ≤
        (1+10*q.δ/2)*layerTime (l.layer b) τ (index r Z)
    rw [l.time]
    have ht := View.radius r h.charges h.tape
    exact ⟨ht.2.1,ht.2.2.1⟩

def frozen : RealAxis.Anchor φ W :=
  ⟨N,D q,rate N Z,rate N Z/2,h.band,h.fixed hH hg⟩

theorem frozen_law : (h.frozen hH hg).law = p.law φ W := rfl

theorem frozen_size {C α : ℝ} (hc : D q ≤ C) (ha : 10*α ≤ tau a) :
    (h.frozen hH hg).sized Z C α := h.sized hc ha

theorem frozen_average {g : Fourier → ℝ}
    (htest : RealAxis.Controlled Z g) :
    (h.frozen hH hg).average g =
      ∫ ω, g (realPart (kernel16 (observed
        (((f.flow r hn).layer (Seed.sample φ W B p.i p.c p.kinetic) (index r Z)).start.A ω)
        (matrixHeat H hH) Z))) ∂(normalProduct P : Measure (Ω × ℝ)) := by
  let y := h.fixed hH hg
  letI := y.physical.space
  have hr := realPart_lipschitz.continuous
  have hr' : Continuous (fun z => g (realPart z)) := htest.continuous.comp hr
  change (∫ z, g z ∂(y.physical.damped : Measure Fourier)) = _
  rw [RealAxis.Return.damped,ProbabilityMeasure.toMeasure_map,
    integral_map hr.measurable.aemeasurable htest.continuous.aestronglyMeasurable,
    RealAxis.Return.complexDamped,ProbabilityMeasure.toMeasure_map,
    integral_map y.physical.my.aemeasurable hr'.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change g (realPart (kernel16 (y.heat.z ω).DH)) =
    g (realPart (kernel16 (observed ((h.band.atLayer y.m).A ω) y.heat.symbol Z)))
  rw [fixed_eq (Z := Z) y.heat (rate_eq h.charges.positive)]

end Tested
end View
end Critical.Seed
