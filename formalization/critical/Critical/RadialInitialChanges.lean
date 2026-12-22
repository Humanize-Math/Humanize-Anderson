import Critical.RadialPhysical

/-! Initial clamped potentials along a fixed-cutoff curve of records.
On restored samples the smoothed noise itself is constant in x. -/
noncomputable section
namespace Critical.Shield.VaryMatrix

open PAM4D FixedMass MeasureTheory Modes Readout Set Filter Topology Seed
open Alarm.Mass Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 85000


open Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {N L : ℝ} (B : ℝ) (p : ℝ → Record.Point N L) {D : Set ℝ}

def start (x : ℝ) :=
  Seed.sample φ (Seed.copy W 0) B (p x).i (p x).c (p x).kinetic

theorem initial_cont {ε : ℝ} (he : ∀ x ∈ D, (p x).i.ε = ε)
    (hc : ContinuousOn (fun x => (p x).c) D) (hg : ContinuousOn (fun x => (p x).g) D)
    (z : ℕ → Ω) : ContinuousOn (fun x => (start W φ B p x).V (restore W z)) D := by
  let ξ := φ.sample (Seed.copy W 0) ε z
  let F (x : ℝ) : C(UnitTorus,ℂ) :=
    ⟨fun u => ((max (-B/ε^2) (min (B/ε^2) ((p x).g * (ξ u).re)) : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min
        (continuous_const.mul (Complex.continuous_re.comp ξ.continuous))))⟩
  have hf : ContinuousOn F D := by
    rw [continuousOn_iff_continuous_restrict]
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hu := continuousOn_iff_continuous_restrict.mp hg
    exact Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min
      ((hu.comp continuous_fst).mul (Complex.continuous_re.comp
        (ξ.continuous.comp continuous_snd)))))
  have hk : ContinuousOn (fun x => ContinuousMap.const UnitTorus (((p x).c-1:ℝ):ℂ)) D := by
    rw [continuousOn_iff_continuous_restrict]
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact Complex.continuous_ofReal.comp
      (((continuousOn_iff_continuous_restrict.mp hc).comp continuous_fst).sub continuous_const)
  have hh : ContinuousOn (fun x => torusMultiplication
      (F x - ContinuousMap.const UnitTorus (((p x).c-1:ℝ):ℂ)) : ℝ → UnitTorusOperator) D :=
    torusMultiplicationCLM.continuous.comp_continuousOn (hf.sub hk)
  refine hh.neg.congr ?_
  intro x hx
  change -initialEffectivePotential B (p x).i.strength (p x).i.ε ((p x).c-1)
    (Resampling.field φ (Seed.copy W 0) (p x).i (restore W z)) =
    -torusMultiplication (F x - ContinuousMap.const UnitTorus (((p x).c-1:ℝ):ℂ))
  rw [restore_field,initialEffectivePotential,he x hx]
  have h : clampedPotential B (p x).i.strength ε ξ = F x := by
    ext u : 1
    have ha : (p x).g = coupling (p x).i.strength ε := by
      rw [Record.Point.g,he x hx]
    simp only [F,ContinuousMap.coe_mk,clampedPotential,ha]
  rw [show φ.sample (Seed.copy W 0) ε z = ξ from rfl,h]


end Critical.Shield.VaryMatrix
