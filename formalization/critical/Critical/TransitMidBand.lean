import Critical.TransitMidRange
import Critical.TransitFreezeBand

noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Modes Readout Filter Set
open scoped FixedMass
local instance transitMidBandInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

private theorem middle_unique {A : Hamiltonian} {R : Operator} (h : IsDomainInverse A R) :
    resolved A = R := by
  have he : ∃ S, IsDomainInverse A S := ⟨R,h⟩
  rw [resolved,dif_pos he,he.choose_spec.unique h]

private theorem middle_eq {D ξ c : ℝ} {b : Record.Band φ W N D ξ c} {j : ℕ}
    (y : b.Heat j (a*Z)) (ht : ξ*N = tau a*Z) (ω : Ω × ℝ) :
    observed ((b.atLayer j).A ω) y.symbol Z = (y.z ω).DH := by
  unfold observed
  dsimp only
  rw [middle_unique (y.inverse ω),← y.principal,← ht]
  exact middle_unique (y.H.atDamping_spec _ (Real.exp_pos _) ω)


namespace Tested
variable (h : Tested W φ q B N p r hn f x) (hm : Middle q N Z)
  {H : KineticMatrix} (hH : matrixCube H (1/8))
  (hg : ∀ ω, (f.flow r hn).Geometry (Seed.sample φ W B p.i p.c p.kinetic) ω (matrixHeat H hH))

include h hm in
theorem middle_parameters : Record.Parameters φ W p (2*β) (rate N Z/2) := by
  have he : rate N Z/2 ≤ tau a := by linarith only [hm.rate_bound,hm.rate_pos]
  obtain ⟨hl,hu,hm,hg,hg',hp⟩ := h.parameters
  exact ⟨hl,by linarith only [hu,he],hm,hg,hg',hp.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg he) (zero_le_one.trans hl)))⟩

def middle_band : Record.Band φ W N (D q) (rate N Z) (rate N Z/2) where
  L := L
  p := p
  C := cap q
  β := 2*β
  layers := h.early.layers h.tape (h.tape.potential h.ready.2) h.principal (point_mass p.size.length p.mass)
    h.clock _ (Seed.physical φ W p) h.charges.ready
  hC := large q
  hβ := h.charges.ready.1
  ha := half_pos hm.rate_pos
  ha' := by
    have hh := hm.rate_bound
    unfold tau a at hh
    linarith only [hh]
  hξ := by linarith only [hm.rate_low]
  hB := ⟨le_max_left _ _,le_max_right _ _⟩
  param := h.middle_parameters hm

def mid_observation : (h.middle_band hm).Observation where
  m := index r Z
  s := a*Z
  J := H
  cube := hH
  rate := le_rfl
  log := hm.log
  radius := by
    rw [rate_eq hm.positive]
    unfold tau a
    linarith only [hm.pos]
  distance :=
    let ht := View.middle_radius r hm h.tape
    h.early.distance h.tape (h.tape.potential h.ready.2) h.principal (point_mass p.size.length p.mass)
      h.clock _ (Seed.physical φ W p) h.charges.ready
      (Real.exp_pos _) hm.damp.1 hm.damp.2
      (show β ≤ 250000*β by linarith only [q.beta])
      ht.1 ht.2.2.2 hm.small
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
    have ht := View.middle_radius r hm h.tape
    exact ⟨ht.2.1,ht.2.2.1⟩

def mid_anchor : RealAxis.Anchor φ W :=
  ⟨N,D q,rate N Z,rate N Z/2,h.middle_band hm,h.mid_observation hm hH hg⟩

theorem mid_size :
    (h.mid_anchor hm hH hg).sized N (D q) (2*β/1000) := by
  change D q ≤ D q ∧ 10*(2*β/1000)*N ≤ rate N Z*N ∧ rate N Z*N ≤ N
  refine ⟨le_rfl,mul_le_mul_of_nonneg_right ?_ hm.positive.le,
    mul_le_of_le_one_left hm.positive.le (hm.rate_bound.trans (by norm_num [tau,a]))⟩
  linarith only [hm.rate_low,hm.rate_pos,q.beta]

theorem mid_average {g : Fourier → ℝ}
    (htest : RealAxis.Controlled N g) :
    (h.mid_anchor hm hH hg).average g =
      ∫ ω, g (realPart (kernel16 (observed
        (((f.flow r hn).layer (Seed.sample φ W B p.i p.c p.kinetic) (index r Z)).start.A ω)
        (matrixHeat H hH) Z))) ∂(normalProduct P : Measure (Ω × ℝ)) := by
  let y := h.mid_observation hm hH hg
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
    g (realPart (kernel16 (observed (((h.middle_band hm).atLayer y.m).A ω) y.heat.symbol Z)))
  rw [middle_eq (Z := Z) y.heat (rate_eq hm.positive)]

end Tested
end View
end Critical.Seed
