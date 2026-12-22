import Critical.BornContact
import Critical.TangentStartLimit

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartSourcesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartSourcesTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


variable {s : ℝ}
local notation "e" => torusOperatorMode 1

theorem standard_entry (γ : ℝ) (j k : I) :
    Couples W (fun z => ⟪e j,freeNoise φ W i γ z (e k)⟫_ℂ)
      (((γ:ℂ)*transform φ (i.ε • periodicFrequency 1 (j-k))) • e (k-j)) := by
  have hh := (mode_couples φ W i (j-k)).mul (γ:ℂ)
  rw [neg_sub,← mul_smul] at hh
  simp only [freeNoise,ContinuousLinearMap.smul_apply,inner_smul_right,ξ_entry]
  exact hh

theorem standard_slots (hg : 0 < γ) (hs : 0 < s) : Slots W (freeNoise φ W i γ) s γ := by
  refine ⟨hg.le,fun j k => ⟨_,?_,standard_entry φ W i γ j k⟩⟩
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hg.le]
  have hj := weight_one hs j
  have hk := weight_one hs k
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((transform_norm _ _).trans (one_le_mul_of_one_le_of_one_le hj hk)) hg.le

variable {φ}
def logSource (d : JetSplit φ) (γ : ℝ) (z : Ω) : Op :=
  (d.a:ℂ) • freeNoise d.up W i γ z - (d.b:ℂ) • freeNoise d.down W i γ z

def logCost (d : JetSplit φ) := 4*d.a*(d.up.radius^2+d.down.radius^2)

theorem logCost_nn (d : JetSplit φ) : 0 ≤ logCost d := by
  have := d.positive
  unfold logCost
  positivity

theorem log_slots (d : JetSplit φ) (hg : 0 < γ) (hs : 0 < s) :
    Slots W (logSource W i d γ) s (logCost d * γ*(i.ε^2/s)) := by
  have hd := d.positive
  have hL := logCost_nn d
  refine ⟨by positivity,fun j k => ?_⟩
  let z := i.ε • periodicFrequency 1 (j-k)
  refine ⟨(d.a:ℂ) * (γ:ℂ) * (transform d.up z-transform d.down z),?_,?_⟩
  · have hh : ‖transform d.up z-transform d.down z‖ ≤
        2*(d.up.radius^2+d.down.radius^2)*i.ε^2*frequency (j-k) := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans ?_
      rw [norm_sub_rev (1:ℂ)]
      exact (add_le_add (transform_small d.up i.ε (j-k))
        (transform_small d.down i.ε (j-k))).trans_eq (by ring)
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg hd.le,Real.norm_of_nonneg hg.le]
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
    have hw := mul_le_mul_of_nonneg_left (weight_diff hs j k)
      (by positivity : 0 ≤ d.a*γ*(2*(d.up.radius^2+d.down.radius^2))*i.ε^2/s)
    unfold logCost
    convert hw using 1 <;> field_simp <;> ring
  · have ht := ((standard_entry d.up W i γ j k).mul (d.a:ℂ)).add
      ((standard_entry d.down W i γ j k).mul (-(d.b:ℂ)))
    rw [← mul_smul,← mul_smul,← add_smul] at ht
    have hc : (d.a:ℂ)*(γ:ℂ)*(transform d.up z-transform d.down z) =
        (d.a:ℂ) * ((γ:ℂ)*transform d.up z) + (-(d.b:ℂ))*((γ:ℂ)*transform d.down z) := by
      rw [cancel d]
      ring
    rw [hc]
    simp only [logSource,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      inner_sub_right,inner_smul_right]
    simp only [neg_mul,← sub_eq_add_neg] at ht ⊢
    exact ht

end Critical.Trajectory.FirstContact.Outer.Start
