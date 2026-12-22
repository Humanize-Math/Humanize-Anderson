import Critical.OriginTouchLifting

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchPushFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchPushTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

structure Leaf (T : Ω → Tape j) (Λ : Ω → ℝ) (M : Tape j → Op) : Prop where
  measurable : ∀ f, Measurable (fun z => M z f)
  size : ∀ z, ‖M (T z)‖ ≤ Λ z
  inside : ∀ z {f x r}, Inside f x r → Inside (M (T z) f) x r
  same : ∀ z x {R : ℝ}, 0 < R → ∀ {f}, Inside f x (12*R) →
    M (T z) f = M (splice x (12*R) R (T z)) f
  tip : ∀ z x R, ‖M (T z) - M (splice x (12*R) R (T z))‖ ≤ Λ z

theorem shrink {u : UnitTorus} (hr : 0 < R) (hu : dist u x ≤ R)
    (hf : Inside f x (R/4)) : Inside f u (12*R) := by
  filter_upwards [hf] with a ha hd
  apply ha
  intro ht'
  apply hd
  change dist a u ≤ 12*R
  change dist a x ≤ R/4 at ht'
  linarith only [ht',dist_triangle a x u,dist_comm u x,hu,hr]

omit [MeasurableSpace Ω] in
theorem Port.push (h : Port T₀ Λ S₁ w B D κ) (k : Leaf T₀ Λ S₂) :
    Port T₀ (fun z => Λ z^2) (fun u => S₂ u*S₁ u) w (3*B) D κ := by
  have hw := h.lower
  have hb := h.cost
  have h₀ (z) := (norm_nonneg _).trans (k.size z)
  have size {c : H} z (hh : ‖c‖ ≤ w^2*(B*Λ z)) :
      ‖S₂ (T₀ z) c‖ ≤ w^2*(3*B*Λ z^2) := by
    refine ((S₂ (T₀ z)).le_of_opNorm_le (k.size z) c).trans
      ((mul_le_mul_of_nonneg_left hh (h₀ z)).trans ?_)
    nlinarith only [show 0 ≤ B*Λ z^2*w^2 by positivity]
  refine ⟨hw,h.radius,by positivity,fun f =>
    measurable_operator_apply_random _ k.measurable (h.measurable f),?_,?_,?_⟩
  · intro x f hf z
    exact size z (h.size hf z)
  · intro x f hf z R hr
    obtain ⟨c,hi,hu,hc⟩ := h.cut hf z hr
    refine ⟨S₂ (T₀ z) c,k.inside z hi,size z hu,?_⟩
    rw [ContinuousLinearMap.mul_apply,← map_sub]
    refine ((S₂ (T₀ z)).le_of_opNorm_le (k.size z) _).trans
      ((mul_le_mul_of_nonneg_left hc (h₀ z)).trans ?_)
    unfold toll
    linarith only [show 0 ≤ w^2*B*Λ z^2*Real.exp (-(κ*(R/w))) by positivity]
  intro x f hf R hr z u hu
  let v := splice u (12*R) R (T₀ z)
  let a := S₁ (T₀ z) f
  let b := S₁ v f
  let M := S₂ (T₀ z)
  let N := S₂ v
  obtain ⟨c,hi,-,hc⟩ := h.cut hf z hr
  have ht := (mul_le_mul_of_nonneg_right h.radius hw.le).trans hr
  have hd : M c = N c := k.same z u (by linarith only [ht,hw]) (shrink
    (by linarith only [ht,hw]) hu hi)
  have he : M a-N b=(M-N) (a-c)+N (a-b) := by
    rw [ContinuousLinearMap.sub_apply,map_sub,map_sub,map_sub,hd];abel
  have hv : ‖N‖ ≤ 2*Λ z := by
    have hh : ‖N‖-‖M‖ ≤ ‖M-N‖ := (norm_sub_norm_le N M).trans_eq (norm_sub_rev N M)
    linarith only [hh,show ‖M-N‖ ≤ Λ z from k.tip z u R,show ‖M‖ ≤ Λ z from k.size z]
  change ‖M a-N b‖ ≤ _
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add
    (((M-N).le_of_opNorm_le (k.tip z u R) _).trans (mul_le_mul_of_nonneg_left hc (h₀ z)))
    ((N.le_of_opNorm_le hv _).trans (mul_le_mul_of_nonneg_left (h.change hf hr z u hu)
      ((norm_nonneg _).trans hv)))).trans_eq ?_)
  unfold toll
  ring
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

