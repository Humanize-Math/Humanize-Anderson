import Critical.TangentStartSpec

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartFreeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartFreeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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




variable {E : Set Ω} {δ : ℝ} {y : Contact Ω δ} {T : Ω → Op}
  {α ℓ : ℝ}
open Shield.Alarm Residual.Touch


open Modulation

theorem Slots.valid (h : Slots W T y.S D)
    (hy : y.S ≤ 1) (hm : ∀ f, Measurable fun z => T z f) (x x' : UnitTorus) :
    Major P E 128 (fun z => y.S*‖⟪free y x,T z (free y x')⟫_ℂ‖)
      (32*heatCap^2*D) := by
  have hs := y.positive
  have hn := h.nn
  have hm' : Measurable (fun z => ⟪free y x,T z (free y x')⟫_ℂ) :=
    (show Continuous (fun u : H => ⟪free y x,u⟫_ℂ) by fun_prop).measurable.comp (hm _)
  have he := h.limit y.positive heatCap_pos.le (free_controlled y hy x)
    (free_controlled y hy x')
  exact ((Major.full (by positivity) hm'.aestronglyMeasurable he).scale hs.le).less
    (le_of_eq (by field_simp;ring))

theorem standard_source (hcell : i.ε * φ.radius < 1 / 2)
    (hg : 0 < γ) (hy : y.S ≤ 1) (hl : y.S/i.ε^2 ≤ ℓ)
    (hr : Regular y B) (hB : sampleCost φ * B ≤ C) (hC : 32*heatCap^2 ≤ C)
    (hh : eLpNorm (peak φ W i y.S γ) 512 μ ≤ ENNReal.ofReal (C * ℓ)) :
    Source P E y (freeNoise φ W i γ) C γ ℓ γ := by
  have hs := y.positive
  have hc : 0 ≤ C := le_trans (by positivity) hC
  have he := i.positive
  have hn := sampleCost_nn φ
  have hp := zero_le_one.trans hr.big
  have hu : 0 ≤ ℓ := le_trans (by positivity) hl
  constructor
  · intro x
    have hm := (free_meas φ W i γ (free y x)).aestronglyMeasurable («μ» := μ)
    have h := field_moment φ W i hcell hg (free y x)
    refine ((Major.full (by positivity) hm h).scale hs.le).less ?_
    calc
      _ = sampleCost φ * ‖free y x‖ * (γ*(y.S/i.ε^2)) := by ring
      _ ≤ sampleCost φ * B * (γ*ℓ) := by gcongr; exact hr.free x
      _ ≤ _ := by gcongr
  · refine (Major.full (by positivity) (peak_measurable φ W i y.S γ).aestronglyMeasurable
      hh).mono le_rfl (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (peak_nn φ W i hs hg z)]
    exact peak_bound φ W i hs hg z
  · intro x x'
    exact (Slots.valid W (standard_slots φ W i hg hs) hy (free_meas φ W i γ) x x').less
      (mul_le_mul_of_nonneg_right hC hg.le)
  · intro z f g
    rw [freeNoise,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      inner_smul_left,inner_smul_right,Complex.conj_ofReal,torusMultiplication_symmetric _
        (fun x => Complex.conj_eq_iff_im.mpr (φ.sample_real W i.ε z x))]

end Critical.Trajectory.FirstContact.Outer.Start
