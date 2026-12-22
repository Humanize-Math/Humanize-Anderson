import Critical.TangentStartSlots

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartLimitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartLimitTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {v a b d t p c γ : ℝ}

open Ward Shield.RollingNoise.Six
open scoped NNReal ENNReal
local notation "ν" => (volume : Measure UnitTorus)


variable {W} {s : ℝ} {T : Ω → Op}

theorem Couples.meas (h : Couples W X f) : AEStronglyMeasurable X μ := by
  obtain ⟨v,w,he,_⟩ := h
  have hm : Measurable (mixed W v w) := by
    exact (Complex.continuous_ofReal.measurable.comp (W.measurable_evaluate v)).add
      ((Complex.continuous_ofReal.measurable.comp (W.measurable_evaluate w)).const_mul _)
  exact hm.aestronglyMeasurable.congr he.symm

def Controlled (s A : ℝ) (f : H) : Prop :=
  ∀ u : Finset I, (∑ j ∈ u, column s f j) ≤ A/s ∧
    (∑ j ∈ u, (column s f j)^2) ≤ A^2

namespace Slots

theorem part_limit (v : H) : Tendsto (fun u => part u v) atTop (𝓝 v) := by
  have h := (torusOperatorFourierBasis 1).hasSum_repr v
  simp only [torusOperatorFourierBasis_apply] at h
  exact h

theorem limit (h : Slots W T s D) (hs : 0 < s) (ha : 0 ≤ A)
    (hf : Controlled s A f) (hg : Controlled s A g) :
    eLpNorm (fun z => ⟪f,T z g⟫_ℂ) 128 μ ≤ ENNReal.ofReal (32*D*A^2/s) := by
  obtain ⟨u,hu⟩ := (atTop : Filter (Finset I)).exists_seq_tendsto
  choose r hr hh using fun n => h.truncation hs (u n) ha (hf (u n)).1 (hg (u n)).2
  have ht (z) : Tendsto (fun n => ⟪part (u n) f,T z (part (u n) g)⟫_ℂ) atTop
      (𝓝 ⟪f,T z g⟫_ℂ) :=
    ((part_limit f).comp hu).inner ((T z).continuous.continuousAt.tendsto.comp
      ((part_limit g).comp hu))
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hh n).meas) _
    (.of_forall ht)).trans ((liminf_le_liminf ?_).trans_eq
      (tendsto_const_nhds (x := ENNReal.ofReal (32*D*A^2/s))).liminf_eq)
  exact .of_forall fun n => (hh n).power.trans (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_left (hr n) (by norm_num : (0:ℝ) ≤ 32)).trans_eq (by ring)))

end Slots
end Critical.Trajectory.FirstContact.Outer.Start
