import PaperAlignment.CommonPhiDetuneRate

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology Setup
open scoped FixedMass InnerProductSpace ComplexConjugate ENNReal
local instance commonPhiDetuneExitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance commonPhiDetuneExitSep : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
universe v
variable {Ω : Type v} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
open scoped ContDiff
open PaperAlignment.StayOuter
open Readout

theorem recorded_detuned (f : UnitTorusL2) {C R : ℝ} (hc : 0 < C) (hR : 1 ≤ R)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℝ in atTop, ∀ {L : ℝ} (p : Record.Point N L) (b : Probe f) (J : ℝ),
      (record φ W p).Estimates b (P : Measure Ω) J C →
      p.g^2/p.i.ε^2/R ≤ |p.c-1-p.g^2*(record φ W p).contraction (P : Measure Ω)| →
      RecordResidual p φ W f δ := by
  filter_upwards [detune_rate f hc hR hδ] with N hr
  intro L p b J h hm
  let a := record φ W p
  let I := a.contraction (P : Measure Ω)
  have hg := a.positive
  have he := p.i.positive
  have hp := zero_lt_one.trans_le hR
  refine ⟨a.g^(5/4:ℝ),p.c-1-a.g^2*I,a.g^2/(2*p.i.ε^2)/R,a.costE (64*C),a.costD (64*C),
    a.trial b I,Real.rpow_pos_of_pos hg _,by positivity,?_,h.corrector,?_,hr p.i p.size⟩
  · rw [show 2*(a.g^2/(2*p.i.ε^2)/R) = a.g^2/p.i.ε^2/R by ring]
    exact hm
  · simp only [a,record_residual]
    exact ⟨(h.residual p.c).integrable,(h.residual p.c).bound⟩

theorem recorded_detune_three {f : UnitTorusL2} (hf : StayProbe f) {δ R : ℝ}
    (hδ : 0 < δ) (hR : 1 ≤ R) :
    ∀ᶠ N in atTop, ∀ {L} (p : Record.Point N L),
      δ ≤ 1 - M P (realEntry (RecordContour.original p φ W) f) →
      |p.c-1-p.g^2*(record φ W p).contraction (P : Measure Ω)| < p.g^2/p.i.ε^2/R := by
  obtain ⟨b⟩ := probe_three hf
  obtain ⟨K,hK,hk⟩ := uniform_cost_three φ W f hf
  filter_upwards [hk,recorded_detuned φ W f hK hR hδ] with N hcost h
  intro L p hp
  apply lt_of_not_ge
  intro hm
  have hh := h p b (threshold φ) (hcost p.i p.size p.G (record φ W p).cube b) hm
  exact (not_le.mpr hh.exit.smallLift.small) hp

end Critical.Trajectory.FirstContact.Outer
