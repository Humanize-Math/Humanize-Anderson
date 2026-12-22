import PaperAlignment.ShapeContinuity
import PaperAlignment.SingleReadout
import PaperAlignment.SingleOrders

/-! Continuity of the limiting kernel laws and of every zero-mass
calibration, without a separate assumption about measurable dependence
of the physical masses on the microscopic parameters. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

variable {ν : ℝ → ℝ → Law}

theorem joint_orders (h : ∀ u, KernelFamily φ W u (ν u)) {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : ℝ × ℝ => orderLaw t (ν p.1 p.2)) := by
  let e := lawHomeo
  have hw (u m : ℝ) : Tendsto (orderLaw t ∘ actual φ W)
      (window φ W u (𝓝 m)) (𝓝 (orderLaw t (ν u m))) := by
    obtain ⟨μ,_,hμ⟩ := (h u).orders t ht
    obtain ⟨hm,_,hc⟩ := hμ m
    rw [orderLaw_compatible hc]
    exact hm.congr' (.of_forall fun z => (orderLaw_actual (φ := φ) (W := W) ht z).symm)
  have hc : Continuous (fun p : ℝ × ℝ => e.symm (orderLaw t (ν p.1 p.2))) :=
    joint_weak (f := e.symm ∘ (orderLaw t ∘ actual φ W))
      (ν := fun u m => e.symm (orderLaw t (ν u m)))
      (fun u m => (e.symm.continuous.tendsto _).comp (hw u m))
  simpa only [Function.comp_def,Homeomorph.apply_symm_apply] using e.continuous.comp hc

def corrected (ν : ℝ → ℝ → Law) (C : ℝ) (θ : ℝ) := ν (θ-C)

theorem mass_calibration (h : ∀ u, KernelFamily φ W u (ν u)) (C : ℝ) (j k : ℕ) :
    Continuous (Single.calibration (corrected ν C) Single.massReadout j k) := by
  obtain ⟨B,hB⟩ := Single.massReadout_bounded j k
  exact calibration h C _ (Single.massReadout_continuous j k)
    (B := B) (fun x => (Real.norm_eq_abs _).trans_le (hB x))

theorem recovery_of_estimates (h : ∀ u, KernelFamily φ W u (ν u)) (C : ℝ)
    {T : ℕ → ℕ → Fourier → ℝ} (ht : ∀ j k, Measurable (T j k))
    (he : ∀ θ m, ∀ᶠ j in atTop,
      Single.Estimates (corrected ν C) T Single.massReadout θ m j) :
    Single.KernelRecovers (corrected ν C)
      (Single.decode (corrected ν C) T Single.massReadout) :=
  Single.kernel_recovery (shift := fun θ => θ-C) (fun θ => h (θ-C)) ht
    (fun j k => (Single.massReadout_continuous j k).measurable)
    (fun j k => (mass_calibration h C j k).measurable) he

end Critical.Shape
