import FixedMass.PhysicalMarkedMixedTreeDerivative
import FixedMass.TorusSpatialReflection

/-! The two differentiated tree placements are heat products on one
isolated marked endpoint and the three endpoints of the attached pair. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalMarkedMixedTreeHeatProduct (markedFirst attachLeft : Bool) (t : ℝ)
    (z : Fin 3 → UnitTorus) (a b : UnitTorus) : ℝ :=
  compactTorusHeat4 1 t a * ∏ i : Fin 3,
    compactTorusHeat4 1 t (z i-physicalMarkedMixedPlacement markedFirst attachLeft (b-a) i-a)

private theorem continuous_physicalMarkedMixedPlacement (markedFirst attachLeft : Bool) :
    Continuous (physicalMarkedMixedPlacement markedFirst attachLeft) := by
  rw [continuous_pi_iff]
  intro i
  cases markedFirst <;> cases attachLeft <;> fin_cases i <;>
    first | exact continuous_id | exact continuous_const

set_option maxHeartbeats 1300000 in
theorem physicalMarkedMixedRawDerivative_heatProduct {τ t : ℝ} (hτ : 0 < τ) (ht : 0 < t)
    (markedFirst attachLeft : Bool) (z : Fin 3 → UnitTorus) :
    compactRelativeMeasureSmoothing4 1 t (physicalMarkedMixedRawDerivative τ markedFirst attachLeft) (fun _ => 1) z =
      ((2*τ)*(∫ a : UnitTorus, ∫ b : UnitTorus,
        compactTorusHeat4 1 τ (b-a)*physicalMarkedMixedTreeHeatProduct markedFirst attachLeft t z a b) : ℝ) := by
  let ψ (w : Fin 3 → UnitTorus) := (compactDiagonalProfile4 1 t (z-w) : ℂ)
  have hψ : Measurable ψ := (Complex.continuous_ofReal.measurable.comp
    (compactDiagonalProfile4_measurable 1 t)).comp (measurable_const.sub measurable_id)
  let G := physicalMarkedMixedPlacement markedFirst attachLeft
  let p := compactTorusHeat4 1 t
  let k := compactTorusHeat4 1 τ
  have hp : Continuous p := uvCompactTorusHeat4_continuous ht
  have hk : Continuous k := uvCompactTorusHeat4_continuous hτ
  let A (a b : UnitTorus) := k (b-a)*physicalMarkedMixedTreeHeatProduct markedFirst attachLeft t z a b
  let F (a d : UnitTorus) := k d*(p a*∏ i : Fin 3,p (z i-G d i-a))
  have hC : Continuous (uncurry F) := by
    change Continuous (fun q : UnitTorus × UnitTorus => k q.2*(p q.1*∏ i : Fin 3,p (z i-G q.2 i-q.1)))
    exact (hk.comp continuous_snd).mul ((hp.comp continuous_fst).mul (continuous_finset_prod _ fun i _ =>
      hp.comp ((continuous_const.sub ((continuous_apply i).comp
        ((continuous_physicalMarkedMixedPlacement markedFirst attachLeft).comp continuous_snd))).sub continuous_fst)))
  have hFI : Integrable (uncurry F) ((volume : Measure UnitTorus).prod volume) :=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFib (a : UnitTorus) : (∫ b,A a b) = ∫ d,F a d := by
    calc
      _ = ∫ d,A a (d+a) := (integral_add_right_eq_self (μ := (volume : Measure UnitTorus)) (A a) a).symm
      _ = _ := integral_congr_ae (.of_forall fun d => by
        dsimp only [A,F,physicalMarkedMixedTreeHeatProduct,p,k,G]
        rw [add_sub_cancel_right])
  have hSwap : (∫ a,∫ b,A a b) = ∫ d,k d*compactDiagonalProfile4 1 t (z-G d) := by
    simp_rw [hFib]
    rw [integral_integral_swap hFI]
    apply integral_congr_ae
    refine .of_forall fun d => ?_
    change (∫ a,k d*(p a*∏ i : Fin 3,p (z i-G d i-a))) = _
    rw [integral_const_mul]
    rfl
  unfold compactRelativeMeasureSmoothing4
  change (∫ w,ψ w*1 ∂physicalMarkedMixedRawDerivative τ markedFirst attachLeft) = _
  simp only [mul_one]
  rw [physicalMarkedMixedRawDerivative_test hτ markedFirst attachLeft hψ,hSwap]
  have hFun (d : UnitTorus) : angledHeatPathIntegrand4 1 1 0 τ d*ψ (G d) =
      ((k d*compactDiagonalProfile4 1 t (z-G d):ℝ):ℂ) := by
    rw [angledHeatPathIntegrand4,angledTorusHeat4_one 1 hτ]
    simp only [zero_mul,neg_zero,Complex.exp_zero,mul_one,one_mul,ψ,k,Complex.ofReal_mul]
  calc
    _ = (2*τ) • (∫ d : UnitTorus, ((k d*compactDiagonalProfile4 1 t (z-G d):ℝ):ℂ)) :=
      congrArg (fun w : ℂ => (2*τ) • w) (integral_congr_ae (.of_forall hFun))
    _ = _ := by
      rw [integral_complex_ofReal,Complex.real_smul,Complex.ofReal_mul]
      push_cast
      ring

end FixedMass
