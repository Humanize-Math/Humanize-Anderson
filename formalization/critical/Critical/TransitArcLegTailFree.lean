import Critical.TransitArcCellSegment
import Critical.TransitArcLegSwitched

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcTailZeroFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcTailZeroSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Trajectory.Body Trajectory.FirstContact.Outer.Residual
variable {x a : Coordinates.Kinetic} {t w C κ : ℝ}

def blank (hx : ‖x‖ ≤ 1/8) : Modes.Sample Unit where
  ref := matrixKinetic (G (0,0,x)) (cube _ hx)
  V _ := 0
  meas _ := measurable_const
  symm _ _ _ := by simp

theorem blank_short (hx : ‖x‖ ≤ 1/8) (hn : ‖x‖ ≤ 1/32) :
    ShortBase (blank hx) (G (0,0,x)) t := by
  refine ⟨cube _ hx,cube _ hn,rfl,?_,?_⟩
  · intro z
    simp [blank]
  intro z ψ u
  simp [blank]

theorem blank_reaction (ht : 0 < t) (hx : ‖x‖ ≤ 1/8) (hn : ‖x‖ ≤ 1/32) (ha : ‖a‖ ≤ 1/8) :
    reaction (blank hx) t a () = switchedGreen ht hx ha := by
  obtain ⟨hs,_⟩ := ((blank_short hx hn).secure ht ha).solve ()
  apply ContinuousLinearMap.ext
  intro u
  let ψ : UnitTorusDomain := ⟨_,hs.inDomain u⟩
  have he : (matrixKinetic (G (0,0,x)) (cube _ hx)).D ψ + screen t a (ψ:E₀) = u := by
    have hh : (blank hx).A () ψ + screen t a (ψ:E₀) = u := hs.apply_inverse u
    simpa only [Modes.Sample.apply,blank,ContinuousLinearMap.zero_apply,add_zero] using hh
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [switched_repr]
  have h₀ : (switchedMass t x a k:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((show (0:ℝ) < 1/2 by norm_num).trans_le
      (switchedMass_half ht hx ha k)).ne'
  rw [Complex.ofReal_inv]
  apply mul_left_cancel₀ h₀
  rw [← mul_assoc,mul_inv_cancel₀ h₀,one_mul]
  change (switchedMass t x a k:ℂ) * (torusOperatorFourierBasis 1).repr (ψ:E₀) k =
    (torusOperatorFourierBasis 1).repr u k
  conv => rhs; rw [← he]
  rw [map_add,lp.coeFn_add,Pi.add_apply,matrixKinetic_repr,screen,
    harmonics_repr (shift_sum ht ha),switchedMass,Complex.ofReal_add,add_mul]
  rfl

theorem blank_rapid (h : ShortRate Unit w t C κ)
    (hx : ‖x‖ ≤ 1/8) (hn : ‖x‖ ≤ 1/32) (ha : ‖a‖ ≤ 1/8) :
    Rapid (switchedGreen h.time hx ha) w C κ := by
  rw [← blank_reaction h.time hx hn ha]
  exact fun {_ _} hf => (blank_short hx hn).rapid h ha () hf

end Critical.LinearFlow.Meter
