import Critical.OriginTouchPort

import Critical.OriginTouchTape

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchLiftingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchLiftingTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

/-- Either coordinate of the input is available without enlarging
the radius on which two tapes must agree. -/
structure Coordinate (π : Tape (j+1) → Tape j) : Prop where
  measurable : Measurable π
  patch : ∀ x R ρ u, π (splice x R ρ u) = splice x R ρ (π u)

theorem back_ok : Coordinate (back (j:=j)) := ⟨back_meas,fun _ _ _ _ => rfl⟩
theorem front_ok : Coordinate (front (j:=j)) := ⟨front_meas,fun _ _ _ _ => rfl⟩

omit [MeasurableSpace Ω]

theorem of_beam (h : Beam S₁ w B D κ) (hl : ∀ z, 1 ≤ Λ z)
    (T : Ω → Tape (j+1)) :
    Port T Λ (S₁ ∘ back) w B D κ := by
  have hw := h.lower
  have hb := h.cost
  have he (z) := le_mul_of_one_le_right hb (hl z)
  refine ⟨hw,h.radius,hb,fun f => (h.measurable f).comp back_meas,?_,?_,?_⟩
  · intro x f hf z
    exact (h.size hf _).trans (mul_le_mul_of_nonneg_left (he z) (sq_nonneg _))
  · intro x f hf z R hr
    obtain ⟨c,hi,hu,hc⟩ := h.cut hf (back (T z)) hr
    exact ⟨c,hi,hu.trans (mul_le_mul_of_nonneg_left (he z) (sq_nonneg _)),hc.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he z) (sq_nonneg _))
        (Real.exp_pos _).le)⟩
  intro x f hf R hr z u hu
  have hh := (mul_le_mul_of_nonneg_right h.radius hw.le).trans hr
  have hm : matchOn j (back (T z)) (splice u (12*R) R (back (T z))) u (12*R) := splice_inner
    (by linarith only [hw,hh]) (back (T z))
  rw [Function.comp_apply,Function.comp_apply,back_ok.patch]
  exact (h.change hf hr (hm.shrink (by linarith only [hu,hh,hw,dist_comm u x]))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he z) (sq_nonneg _))
      (Real.exp_pos _).le)

theorem Port.one (T : Ω → Tape j) (hl : ∀ z, 1 ≤ Λ z)
    (hw : 0 < w) (hd : 8 ≤ D) : Port T Λ (fun _ => 1) w 16 D κ := by
  have h₀ {x f} (hf : Probe w x f) z : ‖f‖ ≤ w^2*(16*Λ z) := by
    linarith only [hf.size,mul_le_mul_of_nonneg_left (hl z) (sq_nonneg w)]
  refine ⟨hw,hd,by norm_num,fun _ => measurable_const,fun {_ _} hf z => h₀ hf z,?_,?_⟩
  · intro x f hf z R hr
    have hu := (mul_le_mul_of_nonneg_right hd hw.le).trans hr
    refine ⟨f,hf.inside.mono (by linarith only [hu,hw]),h₀ hf z,?_⟩
    have hh := zero_le_one.trans (hl z)
    rw [ContinuousLinearMap.one_apply,sub_self,norm_zero]
    unfold toll;positivity
  · intro x f hf R hr z u hu
    have hh := zero_le_one.trans (hl z)
    rw [sub_self,norm_zero]
    unfold toll;positivity

theorem Port.plus (h : Port T₀ Λ S₁ w B D κ) (k : Port T₀ Λ S₂ w C D κ) :
    Port T₀ Λ (fun z => S₁ z + S₂ z) w (B+C) D κ := by
  have hs (z) : w^2*((B+C)*Λ z) = w^2*(B*Λ z)+w^2*(C*Λ z) := by ring
  have ht (z R) : toll w ((B+C)*Λ z) κ R =
      toll w (B*Λ z) κ R + toll w (C*Λ z) κ R := by unfold toll;ring
  refine ⟨h.lower,h.radius,add_nonneg h.cost k.cost,
    fun f => (h.measurable f).add (k.measurable f),?_,?_,?_⟩
  · intro x f hf z
    rw [hs]
    exact (norm_add_le _ _).trans (add_le_add (h.size hf z) (k.size hf z))
  · intro x f hf z R hr
    obtain ⟨c,hi,hu,hc⟩ := h.cut hf z hr
    obtain ⟨d,hj,hv,hd⟩ := k.cut hf z hr
    rw [hs,ht]
    refine ⟨c+d,hi.add hj,(norm_add_le _ _).trans (add_le_add hu hv),?_⟩
    rw [ContinuousLinearMap.add_apply,add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add hc hd)
  intro x f hf R hr z u hu
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,add_sub_add_comm,ht]
  exact (norm_add_le _ _).trans (add_le_add (h.change hf hr z u hu) (k.change hf hr z u hu))
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

