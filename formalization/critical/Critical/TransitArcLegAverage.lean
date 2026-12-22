import Critical.TransitArcLegEvaluation
import Critical.AnnulusEvenSums

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegAverageSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
local instance arcLegAverageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcLegAverageProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

open Shield Shield.Alarm Shield.Alarm.Mass Seed ProbabilityTheory
local notation "ν₁" => (volume : Measure UnitTorus)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {t w A B K D κ R r : ℝ} {b : Seed.Cover w} {x y : UnitTorus} {u v : E₀}
  {M : Op}

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
variable {Q : Ω → Op}
local notation "μ₀" => (P : Measure Ω)


variable {i j : Fin b.n} {hr : 0 < r}


variable {U : Ω × Ω → Op}

def twoCopies (P : ProbabilityMeasure Ω) : ProbabilityMeasure (Ω × Ω) :=
  ⟨(P : Measure Ω).prod (P : Measure Ω),inferInstance⟩

def replaceMean (P : ProbabilityMeasure Ω) (U : Ω × Ω → Op) (z : Ω) : Op :=
  ∫ u, U (z,u) ∂(P : Measure Ω)

theorem kernel_mean (hi : Integrable U ((μ₀).prod μ₀)) (hr : 0 < r)
    (p : UnitTorus × UnitTorus) :
    (fun z => physicalHeatSmoothedKernel hr (replaceMean P U z) p) =ᵐ[μ₀]
      (fun z => ∫ u, physicalHeatSmoothedKernel hr (U (z,u)) p ∂μ₀) := by
  filter_upwards [hi.prod_right_ae] with z hz
  exact ((kernelEval hr p).integral_comp_comm hz).symm

theorem KernelMoments.average (h : KernelMoments (twoCopies P) hr U x y w 4 A)
    (hm : StronglyMeasurable U) (hi : Integrable U ((μ₀).prod μ₀)) :
    KernelMoments P hr (replaceMean P U) x y w 4 A := by
  refine ⟨kernel_joint hm.integral_prod_right' hr,?_⟩
  filter_upwards [h.2] with p hp
  have hh : Bound ((μ₀).prod μ₀) 4 (fun v => physicalHeatSmoothedKernel hr (U v) p) A := hp
  have hs := hh.avg (by decide)
  have he := kernel_mean hi hr p
  exact hs.major (hs.measured.congr he.symm) (he.mono fun _ hx => (congrArg norm hx).le)

theorem KernelMoments.average_diff
    (h : KernelMoments (twoCopies P) hr (fun v => Q v.1 - U v) x y w 4 A)
    (hq : StronglyMeasurable Q) (hm : StronglyMeasurable U) (hi : Integrable U ((μ₀).prod μ₀)) :
    KernelMoments P hr (Q - replaceMean P U) x y w 4 A := by
  have hg : StronglyMeasurable (Q - replaceMean P U) := hq.sub hm.integral_prod_right'
  refine ⟨kernel_joint hg hr,?_⟩
  filter_upwards [h.2] with p hp
  have hh : Bound ((μ₀).prod μ₀) 4
      (fun v => physicalHeatSmoothedKernel hr (Q v.1 - U v) p) A := hp
  have hs := hh.avg (by decide)
  refine hs.major ((kernelEval hr p).continuous.comp_stronglyMeasurable hg).aestronglyMeasurable ?_
  filter_upwards [hi.prod_right_ae] with z hz
  refine le_of_eq (congrArg norm ?_)
  have he : Integrable (fun u => Q z - U (z,u)) μ₀ := (integrable_const _).sub hz
  have hf := (kernelEval hr p).integral_comp_comm he
  rw [integral_sub (integrable_const _) hz,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hf
  exact hf.symm

end Critical.LinearFlow.Meter
