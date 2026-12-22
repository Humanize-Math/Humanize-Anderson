import Critical.OriginTouchPush

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchFieldsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchFieldsTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

namespace Touch
open scoped ENNReal
variable (ψ : UnitTorusMollifier) {l s K : ℝ} {Λ : Ω → ℝ} 

open Shield.Method.Paths
variable {T' : Ω → Tape (j+1)} {π : Tape (j+1) → Tape j}

def stain (s γ : ℝ) (π : Tape (j+1) → Tape j) (u : Tape (j+1)) :=
  (s:ℂ) • raw γ (π u)

def surge (γ : ℝ) (π : Tape (j+1) → Tape j) (u : Tape (j+1)) :=
  y.a.shortGreen y.s * raw γ (π u)

variable {φ W i y}

theorem stain_eq {z : Ω} (h : π (T' z) 0 = φ.sample W i.ε z) (s γ : ℝ) :
    stain s γ π (T' z) = source φ W i s γ z := by
  unfold stain raw
  rw [h];rfl

theorem surge_eq {z : Ω} (h : π (T' z) 0 = φ.sample W i.ε z) (y : Contact Ω δ)
    (γ : ℝ) (f : H) :
    surge y γ π (T' z) f = wave φ W i y γ f z := by
  unfold surge raw
  rw [h];rfl

theorem raw_meas (hp : Coordinate π) (γ : ℝ) :
    Measurable (fun u => raw γ (π u)) := by
  let G (u : FieldSample) := (γ:ℂ) • torusMultiplication u
  have hc : Continuous G := continuous_const.smul torusMultiplicationCLM.continuous
  exact hc.measurable.comp ((measurable_pi_apply 0).comp hp.measurable)

theorem stain_leaf (hp : Coordinate π)
    (ht : ∀ z, π (T' z) 0 = φ.sample W i.ε z)
    (hY : ∀ z, y.S*‖freeNoise φ W i γ z‖ ≤ Λ z) :
    Leaf T' Λ (stain y.S γ π) := by
  constructor
  · intro f
    have hc : Continuous (fun M : Op => (y.S:ℂ) • M f) := by fun_prop
    exact hc.measurable.comp (raw_meas hp γ)
  · intro z
    rw [stain_eq (ht z)]
    exact source_norm hY z
  · intro z f x r hf
    rw [stain_eq (ht z)]
    exact source_inside φ W i γ _ z hf
  · intro z x R hr f hf
    simp only [stain,hp.patch,ContinuousLinearMap.smul_apply]
    rw [same_raw hr (real_input φ W i z (ht z)) hf γ]
  · intro z x R
    have hn := source_norm hY z
    rw [stain,stain,hp.patch,← smul_sub]
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hn) fun u => ?_
    have he : raw γ (π (T' z)) = freeNoise φ W i γ z := by unfold raw;rw [ht];rfl
    rw [ContinuousLinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg y.positive.le]
    refine (mul_le_mul_of_nonneg_left (raw_diff x R (real_input φ W i z (ht z)) γ u)
      y.positive.le).trans ?_
    rw [he]
    simpa only [source,ContinuousLinearMap.smul_apply,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg y.positive.le] using source_bound φ W i y (hY z) u

theorem surge_port (hp : Coordinate π) (ht : ∀ z, π (T' z) 0 = φ.sample W i.ε z)
    (hY : ∀ z, y.S*‖freeNoise φ W i γ z‖ ≤ Λ z)
    (hw : 0 < w) (he : y.S=w^2) (hd : 8 ≤ D) (hc : 0 ≤ C)
    (h : Rapid (y.a.shortGreen y.s) w C κ) (hn : ‖normalized y‖ ≤ 1) :
    Port T' Λ (surge y γ π) w (16*(1+C)) D κ := by
  have hl (z) := (mul_nonneg y.positive.le (norm_nonneg _)).trans (hY z)
  have size {x f} (hf : Probe w x f) z :
      ‖wave φ W i y γ f z‖ ≤ w^2*(16*(1+C)*Λ z) := by
    rw [← normalized_eq]
    refine ((normalized y).le_of_opNorm_le hn _).trans ?_
    rw [one_mul]
    refine (source_bound φ W i y (hY z) _).trans
      ((mul_le_mul_of_nonneg_left hf.size (hl z)).trans ?_)
    have h₀ := hl z
    linarith only [show 0 ≤ C*Λ z*w^2 by positivity]
  refine ⟨hw,hd,by positivity,?_,?_,?_,?_⟩
  · intro f
    have hh : Continuous (fun M : Op => (y.a.shortGreen y.s) (M f)) := by fun_prop
    exact hh.measurable.comp (raw_meas hp γ)
  · intro x f hf z
    rw [surge_eq (ht z)]
    exact size hf z
  · intro x f hf z R hr
    rw [surge_eq (ht z)]
    refine ⟨cut x R _,cut_inside _ _ _,(cut_norm _ _ _).trans (size hf z),?_⟩
    refine (wave_cut φ W i y h hw he hf.inside γ z R).trans ?_
    refine (mul_le_mul_of_nonneg_left ((source_bound φ W i y (hY z) _).trans
      (mul_le_mul_of_nonneg_left hf.size (hl z))) (by positivity)).trans ?_
    have h₀ := hl z
    unfold toll
    linarith only [show 0 ≤ Λ z*w^2*Real.exp (-(κ*(R/w))) by positivity]
  intro x f hf R hr z u hu
  have hh := (mul_le_mul_of_nonneg_right hd hw.le).trans hr
  have hr₀ : 0 < R := by linarith only [hw,hh]
  have hi := shrink hr₀ hu (hf.inside.mono (by linarith only [hh,hw] : w ≤ R/4))
  have h₀ := hl z
  simp only [surge,hp.patch,ContinuousLinearMap.mul_apply]
  rw [same_raw hr₀ (real_input φ W i z (ht z)) hi γ,sub_self,norm_zero]
  unfold toll;positivity
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

