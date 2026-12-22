import Critical.TangentThirdPlatePrice
import Critical.OriginSlopeGreen

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3SineFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3SineTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}


open Modulation ProbabilityTheory
namespace Residual
open Tangent.Cubic (avg)
local notation "τ₃" => Tangent.Cubic.triple
variable {Z F G J : Ω → ℂ} {L E t w : ℝ}

open Slope Shield.Alarm
open TwoLoop.Return.Difference
namespace Central
local notation "I" => PAM4D.Grid 4
local notation "𝓕" => HilbertBasis.repr (torusOperatorFourierBasis 1)
variable {h : ℝ} {a : UnitTorus} {R : ℝ} (l : Fin 4)

def translate (x : UnitTorus) : Op :=
  (torusTranslationIsometry (-x)).toContinuousLinearEquiv.toContinuousLinearMap

def central (h : ℝ) : Op :=
  (Complex.I/((2:ℂ)*(h:ℂ))) • (translate (step l (-h)) - translate (step l h))

def speed (h p : ℝ) := Real.sin (h*p)/h

theorem translate_repr (h : ℝ) (u : H) (k : I) :
    𝓕 (translate (step l h) u) k =
      Complex.exp (Complex.I*↑(h*periodicFrequency 1 k l)) * 𝓕 u k := by
  let T := torusTranslationIsometry (-(step l h))
  have hh := T.inner_map_map (T.symm (torusOperatorMode 1 k)) u
  rw [T.apply_symm_apply] at hh
  simp only [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply]
  refine hh.trans ?_
  rw [show T.symm = torusTranslationIsometry (- -(step l h)) from
    torusTranslationIsometry_symm _,torusTranslationIsometry_mode,inner_smul_left,neg_neg,
    step,compactTorusCharacter_projection,spatialCharacter,← Complex.ofReal_sum]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    ← Complex.exp_conj,map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,neg_neg]
  rw [mul_comm (periodicFrequency 1 k l) h]

theorem central_repr (h : ℝ) (u : H) (k : I) :
    𝓕 (central l h u) k = ↑(speed h (periodicFrequency 1 k l)) * 𝓕 u k := by
  rw [central,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,map_smul,map_sub,
    lp.coeFn_smul,Pi.smul_apply,lp.coeFn_sub,Pi.sub_apply,translate_repr,translate_repr,
    speed,Complex.ofReal_div,Complex.ofReal_sin,Complex.sin,neg_mul,Complex.ofReal_neg,
    mul_comm Complex.I (-((h*periodicFrequency 1 k l:ℝ):ℂ)),
    mul_comm Complex.I ((h*periodicFrequency 1 k l:ℝ):ℂ),smul_eq_mul]
  ring

theorem central_norm (hh : 0 < h) : ‖central l h‖ ≤ 1/h := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [central,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,norm_smul,norm_div,
    norm_mul,Complex.norm_I,Complex.norm_real,show ‖(2:ℂ)‖ = 2 by norm_num,Real.norm_of_nonneg hh.le]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans_eq ?_
  have he (x) : ‖translate x u‖ = ‖u‖ := (torusTranslationIsometry (-x)).norm_map u
  rw [he,he];ring

theorem translate_inside {v : UnitTorus} (hh : ‖v‖ ≤ h) (hf : Inside f a R) :
    Inside (translate v f) a (R+h) := by
  have hm : MeasurePreserving (fun z : UnitTorus => z- -v) volume volume := by
    simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
      (measurePreserving_add_right (volume : Measure UnitTorus) (- -v))
  filter_upwards [torusTranslationIsometry_coe (-v) f,hm.quasiMeasurePreserving.ae hf] with z hz ht
  change _ → torusTranslationIsometry (-v) f z = 0
  intro hi
  rw [hz]
  apply ht
  intro ho
  apply hi
  change z- -v ∈ Shield.testing R a at ho
  rw [Shield.testing,Metric.mem_closedBall] at ho ⊢
  have hv : dist z (z- -v) ≤ h := by rw [dist_eq_norm,sub_sub_cancel,norm_neg];exact hh
  exact (dist_triangle z (z- -v) a).trans (by linarith only [hv,ho])

theorem central_inside (hh : 0 < h) (hf : Inside f a R) :
    Inside (central l h f) a (R+h) := by
  have he : step l (-h) = -step l h := by
    funext j
    change ((↑(if j = l then -h else 0 : ℝ)) : AddCircle (1:ℝ)) =
      -((↑(if j = l then h else 0 : ℝ)) : AddCircle (1:ℝ))
    split <;> simp
  rw [central,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    sub_eq_add_neg,← neg_one_smul ℂ (translate (step l h) f)]
  exact ((translate_inside (show ‖step l (-h)‖ ≤ h by rw [he,norm_neg];exact size l hh) hf).add
    ((translate_inside (size l hh) hf).smul _)).smul _

end Central

end Residual
end Critical.Trajectory.FirstContact.Outer
