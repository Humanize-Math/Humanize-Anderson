import Critical.ClockProfileScalar

/-! The covariance contribution to the kinetic derivative is an integral
of the centered heat energy at each Fourier frequency. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)


theorem row (k : Grid 4) (a : RealAxis.HeatSymbol) (x : ℝ) (u : UnitTorusL2) :
    ⟪(torusOperatorMode 1 k), connector a x u⟫_ℂ = (multiplier a x k : ℂ)*⟪(torusOperatorMode 1 k),u⟫_ℂ := by
  have hh := heat_repr a (pos x) u k
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
    torusOperatorFourierBasis_apply] at hh
  rw [connector,ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,
    hh,multiplier,Complex.ofReal_mul (2*radiusTime x),← mul_assoc]

theorem column (k : Grid 4) (a : RealAxis.HeatSymbol) (x : ℝ) :
    connector a x (torusOperatorMode 1 k) = (multiplier a x k : ℂ) • (torusOperatorMode 1 k) := by
  rw [connector,ContinuousLinearMap.smul_apply,← Complex.coe_smul,multiplier,Complex.ofReal_mul (2*radiusTime x),
    ← smul_smul]
  congr 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext l
  rw [heat_repr a (pos x),map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hl : l = k
  · rw [hl]
  · rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
      (torusOperatorMode_orthonormal 1).inner_eq_zero hl,mul_zero,mul_zero]

def energy (k : Grid 4) (a : RealAxis.HeatSymbol) (x m : ℝ) (V : UnitTorusOperator) :=
  let v := V (torusOperatorMode 1 k) - (m:ℂ) • (torusOperatorMode 1 k)
  (⟪v,connector a x v⟫_ℂ).re

theorem energy_eq (k : Grid 4) (a : RealAxis.HeatSymbol) (x m : ℝ) (V : UnitTorusOperator)
    (hs : ∀ u v, ⟪V u,v⟫_ℂ = ⟪u,V v⟫_ℂ) :
    energy k a x m V =
      (⟪(torusOperatorMode 1 k),(V*connector a x*V) (torusOperatorMode 1 k)⟫_ℂ).re -
        2*multiplier a x k*m*(⟪(torusOperatorMode 1 k),V (torusOperatorMode 1 k)⟫_ℂ).re + multiplier a x k*m^2 := by
  have he : ⟪(torusOperatorMode 1 k),(torusOperatorMode 1 k)⟫_ℂ = 1 := by
    simpa only [if_pos rfl] using orthonormal_iff_ite.mp (torusOperatorMode_orthonormal 1)
      k k
  simp only [energy,map_sub,map_smul,column,inner_sub_left,inner_sub_right,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,he,row,ContinuousLinearMap.mul_apply,
    hs,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,
    Complex.one_im]
  ring


def connectedEnergy (k : Grid 4) (t : ℝ) :=
  ∫ z, energy k v.p.a t (M r j k t) (r.field j t z) ∂μ

def meanProduct (k : Grid 4) (t : ℝ) :=
  multiplier v.p.a t k * (M r j k t)^2

variable {r j} {t : ℝ}
local notation "I" => Icc (r.logRadius j) (r.logRadius (j+1))

namespace Valid
variable [IsProbabilityMeasure μ] (h : Valid r j)
include h

theorem energy_integral (k : Grid 4) (ht : t ∈ I) :
    connectedEnergy r j k t = L r j k t - meanProduct r j k t := by
  obtain ⟨⟨x⟩,⟨y⟩⟩ := h.moments k
  let c := multiplier v.p.a t k
  let b := M r j k t
  have he : connectedEnergy r j k t =
      ∫ z, Y r j k t z - 2*c*b*X r j k t z + c*b^2 ∂μ := by
    exact integral_congr_ae (.of_forall fun z => energy_eq k v.p.a t b _ (h.symm t ht z))
  have hi := (x.int (μ := μ) ht).const_mul (2*c*b)
  have hy := y.int (μ := μ) ht
  have hs : Integrable (fun z => Y r j k t z-2*c*b*X r j k t z) μ := hy.sub hi
  rw [he,integral_add hs (integrable_const _),integral_sub hy hi,
    integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]
  change L r j k t - 2*c*b*b+c*b^2 = L r j k t - c*b^2
  ring

theorem energy_cont (k : Grid 4) :
    ContinuousOn (connectedEnergy r j k) I ∧ ContinuousOn (meanProduct r j k) I := by
  have hc : ContinuousOn (meanProduct r j k) I :=
    (cont_multiplier v.p.a k).continuousOn.mul ((h.cont k).1.pow 2)
  exact ⟨((h.cont k).2.sub hc).congr (fun _ ht => h.energy_integral k ht),hc⟩

end Valid
end Critical.TwoLoop.Physical
