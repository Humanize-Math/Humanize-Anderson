import Critical.ClockModeLeg
import Critical.ClockCubicTrees

/-! Scale averaging commutes with the bounded parameter integrals in the cubic profile. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory Set
set_option maxHeartbeats 450000

variable {G D : KineticMatrix} {k : Grid 4} {t a b c e : ℝ}

structure Blend (G : KineticMatrix) (t : ℝ) (k : Grid 4)
    (F : ℝ → ℝ) (y : ℝ) : Prop where
  cont : Continuous F
  eq : y = gauss G t 1 k*scaled F t

namespace Blend
variable {F H : ℝ → ℝ} {y z : ℝ}

theorem scale (h : Blend G t k F y) (a : ℝ) :
    Blend G t k (fun u => a*F u) (a*y) := by
  refine ⟨continuous_const.mul h.cont,?_⟩
  rw [h.eq,scaled,scaled,intervalIntegral.integral_const_mul]
  ring

theorem add (h : Blend G t k F y) (hh : Blend G t k H z) :
    Blend G t k (fun u => F u+H u) (y+z) := by
  refine ⟨h.cont.add hh.cont,?_⟩
  have hc : Continuous (fun v => v*t) := by fun_prop
  rw [h.eq,hh.eq,scaled,scaled,scaled,intervalIntegral.integral_add
    ((show Continuous (fun v => F (v*t)) from h.cont.comp hc).intervalIntegrable _ _)
    ((show Continuous (fun v => H (v*t)) from hh.cont.comp hc).intervalIntegrable _ _)]
  ring

theorem sub (h : Blend G t k F y) (hh : Blend G t k H z) :
    Blend G t k (fun u => F u-H u) (y-z) := by
  refine ⟨h.cont.sub hh.cont,?_⟩
  have hc : Continuous (fun v => v*t) := by fun_prop
  rw [h.eq,hh.eq,scaled,scaled,scaled,intervalIntegral.integral_sub
    ((show Continuous (fun v => F (v*t)) from h.cont.comp hc).intervalIntegrable _ _)
    ((show Continuous (fun v => H (v*t)) from hh.cont.comp hc).intervalIntegrable _ _)]
  ring

theorem constant (G : KineticMatrix) (t : ℝ) (k : Grid 4) :
    Blend G t k (fun _ => 1) (gauss G t 1 k) := by
  exact ⟨continuous_const,by simp [scaled]⟩

theorem integral {F : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (ha : 0 ≤ a) (hc : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (h : ∀ s, Blend G t k (F s) (y s)) :
    Blend G t k (fun u => ∫ s in (0:ℝ)..a, F s u) (∫ s in (0:ℝ)..a, y s) := by
  have hd : Continuous (fun p : ℝ × ℝ => F p.1 (p.2*t)) := hc.comp
    (by fun_prop : Continuous (fun p : ℝ × ℝ => (p.1,p.2*t)))
  have hi : Integrable (fun p : ℝ × ℝ => F p.1 (p.2*t))
      ((volume.restrict (Ioc (0:ℝ) a)).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hd.continuousOn.integrableOn_compact (μ := (volume : Measure ℝ).prod volume)
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  refine ⟨intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun u s => F s u) (hc.comp continuous_swap) _ _,?_⟩
  simp_rw [fun s => (h s).eq,scaled,intervalIntegral.integral_const_mul]
  simp_rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le ha]
  exact congrArg (gauss G t 1 k * ·)
    (integral_integral_swap (f := fun s v => F s (v*t)) hi)

end Blend

def eRaw (G : KineticMatrix) (k : Grid 4) (a t : ℝ) :=
  Real.exp (-((a-1)*arg G t k))

def xRaw (G D : KineticMatrix) (k : Grid 4) (a t : ℝ) :=
  arg D t k * eRaw G k a t

theorem E_blend (G : KineticMatrix) (t a : ℝ) (k : Grid 4) :
    Blend G t k (eRaw G k a) (E G t a k) := by
  refine ⟨by unfold eRaw arg; fun_prop,?_⟩
  rw [E,scaled,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro q _
  dsimp only
  unfold eRaw gauss arg
  rw [← Real.exp_add]
  congr 1
  ring

theorem X_blend (G D : KineticMatrix) (t a : ℝ) (k : Grid 4) :
    Blend G t k (xRaw G D k a) (X G D t a k) := by
  refine ⟨by unfold xRaw eRaw arg; fun_prop,?_⟩
  rw [X,scaled,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro q _
  dsimp only
  unfold xRaw eRaw insertion gauss arg
  rw [mul_left_comm (Real.exp _),← Real.exp_add]
  rw [show -(1+(a-1)*q)*(t*matrixForm G (periodicFrequency 1 k)) =
    -1*(t*matrixForm G (periodicFrequency 1 k)) + -((a-1)*(q*t*matrixForm G (periodicFrequency 1 k)))
    by ring]
  ring

end Critical.TwoLoop.Quadrature

