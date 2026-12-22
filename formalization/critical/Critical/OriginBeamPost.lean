import Critical.OriginBeamBudget

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamPostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamPostTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4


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

structure Spot (S : Tape j → Op) (C : ℝ) : Prop where
  cost : 0 ≤ C
  measurable : ∀ f, Measurable (fun z => S z f)
  size : ∀ z, ‖S z‖ ≤ C
  support : ∀ {x R f}, Inside f x R → ∀ u, Inside (S u f) x R
  change : ∀ {x R f}, Inside f x R → ∀ {u v}, matchOn j u v x R → S u f=S v f

theorem Spot.beam (h : Spot S₁ C) (hw : 0 < w) (hd : 8 ≤ D) (κ : ℝ) :
    Beam S₁ w (16*C) D κ := by
  have hc := h.cost
  have hb (x f) (hf : Probe w x f) (z : Tape j) : ‖S₁ z f‖ ≤ w^2*(16*C) :=
    ((S₁ z).le_of_opNorm_le (h.size z) _).trans
      ((mul_le_mul_of_nonneg_left hf.size hc).trans_eq (by ring))
  refine ⟨hw,hd,by positivity,h.measurable,fun a => hb _ _ a,?_,?_⟩
  · intro x f hf u R hr
    refine ⟨_,h.support (hf.inside.mono ?_) u,hb x f hf u,?_⟩
    · linarith only [hr,mul_le_mul_of_nonneg_right hd hw.le,hw]
    · rw [sub_self,norm_zero]
      unfold toll
      positivity
  intro x f hf R hr u v hm
  rw [h.change hf.inside (hm.shrink (by
    rw [dist_self];linarith only [hr,mul_le_mul_of_nonneg_right hd hw.le,hw])),sub_self,norm_zero]
  unfold toll
  positivity

theorem Spot.post (h : Spot S₁ C) (k : Beam S₂ w B D κ) :
    Beam (fun z => S₁ z*S₂ z) w (3*C*B) D κ := by
  have hc := h.cost
  have hb := k.cost
  have hw := k.lower
  have cost {v : ℝ} (hv : 0 ≤ v) : C*(v*B) ≤ v*(3*C*B) := by
    linarith only [show 0 ≤ C*v*B by positivity]
  refine ⟨hw,k.radius,by positivity,fun f =>
    measurable_operator_apply_random S₁ h.measurable (k.measurable f),?_,?_,?_⟩
  · intro x f hf u
    exact ((S₁ u).le_of_opNorm_le (h.size u) _).trans
      ((mul_le_mul_of_nonneg_left (k.size hf u) hc).trans (cost (sq_nonneg _)))
  · intro x f hf u R hr
    obtain ⟨g,hi,hs,hh⟩ := k.cut hf u hr
    refine ⟨_,h.support hi u,((S₁ u).le_of_opNorm_le (h.size u) _).trans
      ((mul_le_mul_of_nonneg_left hs hc).trans (cost (sq_nonneg _))),?_⟩
    rw [ContinuousLinearMap.mul_apply,← map_sub]
    refine ((S₁ u).le_of_opNorm_le (h.size u) _).trans ((mul_le_mul_of_nonneg_left hh hc).trans ?_)
    unfold toll
    rw [← mul_assoc C]
    exact mul_le_mul_of_nonneg_right (cost (sq_nonneg _)) (by positivity)
  intro x f hf R hr u v hm
  obtain ⟨g,hi,-,hh⟩ := k.cut hf u hr
  have hj := k.change hf hr hm
  have he := h.change hi (hm.shrink (by rw [dist_self];linarith only [hr,mul_le_mul_of_nonneg_right k.radius hw.le,hw]))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (S₁ u g) _).trans ?_
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,← map_sub,he,← map_sub]
  have hv := (norm_sub_le_norm_sub_add_norm_sub g (S₂ u f) (S₂ v f)).trans
    (add_le_add ((norm_sub_rev _ _).trans_le hh) hj)
  refine (add_le_add (((S₁ u).le_of_opNorm_le (h.size u) _).trans
    (mul_le_mul_of_nonneg_left hh hc)) (((S₁ v).le_of_opNorm_le (h.size v) _).trans
    (mul_le_mul_of_nonneg_left hv hc))).trans_eq ?_
  unfold toll
  ring

theorem Spot.price (h : Spot S₁ C) (k : Beam S₂ w B D κ)
    (hv : Illuminated (P := P) T₀ S₂ V) (hm : Measurable T₀) :
    Illuminated (P := P) T₀ (fun z => S₁ z*S₂ z) (C^2*V) := by
  intro f
  rw [mul_assoc]
  exact (hv f).image (((h.post k).measurable f).comp hm) h.cost
    (fun z => (S₁ (T₀ z)).le_of_opNorm_le (h.size _) _)

end Residual
end Critical.Trajectory.FirstContact.Outer

