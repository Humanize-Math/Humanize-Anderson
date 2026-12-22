import Critical.TangentStartSources
import Critical.TangentThirdCov

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartCubicNoiseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartCubicNoiseTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


open Tangent.Cubic (avg)
local notation "e" => torusOperatorMode 1
variable {Z U V : Ω → ℂ}

variable {s : ℝ} {a₁ a₂ : I → ℝ} {F G : Ω → Op} {j k : I}

def Tone (X : Ω → ℂ) (j : I) (C : ℝ) :=
  ∃ a : ℂ, ‖a‖ ≤ C ∧ Couples W X (a • e j)

def note (F : Ω → Op) (j k : I) (z : Ω) : ℂ := ⟪e j,F z (e k)⟫_ℂ

def Tones (F : Ω → Op) (a : I → ℝ) :=
  ∀ j k, Tone W (note F j k) (k-j) (a (k-j))

variable {W}
theorem Tone.nonneg (h : Tone W X j A) : 0 ≤ A := by
  obtain ⟨_,ha,_⟩ := h
  exact (norm_nonneg _).trans ha

theorem Tone.linear (h : Tone W X j A) : LinearTest W X := by
  obtain ⟨_,_,ha⟩ := h
  exact coupled_linear ha

theorem Tone.covariance (h : Tone W X j A) (g : Tone W Y k B) :
    ‖avg μ (X*Y)‖ ≤ if -j = k then A*B else 0 := by
  have hc := h.nonneg
  obtain ⟨a,ha,hh⟩ := h
  obtain ⟨b,hb,hg⟩ := g
  rw [hh.diagonal hg]
  split
  · rw [norm_mul]
    exact mul_le_mul ha hb (norm_nonneg _) hc
  · exact le_of_eq (norm_zero)

theorem Tones.nn (h : Tones W F a₁) (k : I) : 0 ≤ a₁ k := by
  simpa only [sub_zero] using (h 0 k).nonneg

theorem Tones.plain (h : Tones W F a₁) (j k : I) : LinearTest W (note F j k) :=
  (h j k).linear

variable (W)
theorem free_tones (hg : 0 < γ) : Tones W (freeNoise φ W i γ) (fun _ => γ) := by
  refine fun j k => ⟨_,?_,standard_entry φ W i γ j k⟩
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hg.le]
  exact mul_le_of_le_one_right hg.le (transform_norm _ _)

variable {φ}
theorem log_tones (d : JetSplit φ) (hg : 0 < γ) (hs : 0 < s) :
    Tones W (logSource W i d γ) (fun k => logCost d * γ*(i.ε^2/s)*weight s k) := by
  intro j k
  have he : note (logSource W i d γ) j k = note (logSource W i d γ) 0 (k-j) := by
    funext z
    simp only [note,logSource,freeNoise,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,inner_sub_right,inner_smul_right,ξ_entry,
      zero_sub,neg_sub]
  rw [he]
  have hw : weight s 0 = 1 := by simp [weight,frequency,periodicFrequency,gridPoint]
  obtain ⟨a,ha,hf⟩ := (log_slots W i d hg hs).pair 0 (k-j)
  rw [sub_zero] at hf
  rw [hw,mul_one] at ha
  exact ⟨a,ha,hf⟩

end Critical.Trajectory.FirstContact.Outer.Start
