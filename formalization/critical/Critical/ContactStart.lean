import Critical.ContactSteps

/-! No change in the clipping probability when the original noise
is evaluated on its own coordinates. Off this event the starting
Hamiltonian agrees on the entire Fourier domain. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Trajectory

private def exceptionAt (B : ℝ) (i : Cutoff) : Set FieldSample :=
  {g | clampedPotential B i.strength i.ε g ≠ rawPotential i.strength i.ε g}

private theorem exceptionAt_measurable (B : ℝ) (i : Cutoff) : MeasurableSet (exceptionAt B i) := by
  let E (z : UnitTorus) := {g : FieldSample |
    clampedPotential B i.strength i.ε g z = rawPotential i.strength i.ε g z}
  have he (z : UnitTorus) : IsClosed (E z) := by
    have hc : Continuous (fun g : FieldSample => coupling i.strength i.ε * (g z).re) :=
      continuous_const.mul (Complex.continuous_re.comp (continuous_eval_const z))
    exact isClosed_eq (Complex.continuous_ofReal.comp
      (continuous_const.max (continuous_const.min hc))) (Complex.continuous_ofReal.comp hc)
  have heq : exceptionAt B i = (⋂ z, E z)ᶜ := by
    ext g
    change (clampedPotential B i.strength i.ε g ≠ rawPotential i.strength i.ε g) ↔
      g ∉ ⋂ z, E z
    constructor
    · exact fun hg hm => hg (ContinuousMap.ext (fun z => Set.mem_iInter.mp hm z))
    · exact fun hm hg => hm (Set.mem_iInter.mpr fun z => DFunLike.congr_fun hg z)
  rw [heq]
  exact (isClosed_iInter he).isOpen_compl.measurableSet


def exceptionSet (B : ℝ) :=
  φ.sample (Seed.copy W 0) p.i.ε ⁻¹' exceptionAt B p.i

theorem exception_measurable (B : ℝ) :
    MeasurableSet (exceptionSet W φ p B) :=
  (exceptionAt_measurable B p.i).preimage (φ.measurable_sample _ _)

include h in
theorem exception_bound :
    (Seed.product P : Measure (ℕ → Ω)).real (exceptionSet W φ p B) ≤ Real.exp (-N) := by
  have he := Resampling.event φ (Seed.copy W 0) p.i (exceptionAt_measurable B p.i)
  unfold exceptionSet Measure.real
  rw [← he]
  exact h.price.trans (Real.exp_le_exp.mpr (by linarith only [h.good.1.2.1]))

theorem reached_start (u : ℕ → Ω) (hu : u ∉ exceptionSet W φ p B) :
    (m.reached W φ q p r h 0).start.A u =
      p.direct.A (φ.sample (Seed.copy W 0) p.i.ε u) := by
  let V := Seed.copy W 0
  let z := restore W u
  change (Seed.sample φ V B p.i p.c p.kinetic).A z = _
  have he : clampedPotential B p.i.strength p.i.ε (Resampling.field φ V p.i z) =
      rawPotential p.i.strength p.i.ε (Resampling.field φ V p.i z) := by
    rw [show Resampling.field φ V p.i z = _ from restore_field W φ p.i u]
    exact not_ne_iff.mp hu
  rw [RecordContour.direct p (φ.sample_real V p.i.ε u)]
  refine LinearMap.ext fun v => ?_
  rw [Sample.apply,Seed.agrees φ V _ _ _ z he,p.operator_apply,
    show Resampling.field φ V p.i z = _ from restore_field W φ p.i u]
  rw [add_sub_assoc]
  rfl

end Critical.Shield.Method
