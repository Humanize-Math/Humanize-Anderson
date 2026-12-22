import Critical.TransitEndTail
import Critical.TransitPointSum
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitEndSilentInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open scoped ContinuousMap
open Shot

private theorem quiet_heat {σ t R : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    {f : UnitTorusDomain} {x : UnitTorus} (hf : Screen.Supported f (testing R x)) :
    ∀ᵐ y ∂(volume : Measure UnitTorus), R+Real.sqrt t/10 < dist y x →
      Screen.CutHeat.operator hσ (χ_measurable t) (χ_range t) (f:UnitTorusL2) y = 0 := by
  let hu := torusHeatKernel_bounded (L := 1) hσ
  have he := boundedIntegralKernelOperator_coe
    (Screen.CutHeat.kernel_measurable σ (χ_measurable t)) hu.choose_spec.1
    (fun z => (Screen.CutHeat.kernel_norm_le σ (χ_range t) z).trans (hu.choose_spec.2 z))
    (f:UnitTorusL2)
  unfold Screen.CutHeat.operator
  filter_upwards [he] with y hy
  intro hd
  rw [hy,boundedIntegralKernelFn]
  refine Eq.trans (integral_congr_ae (g := fun _ => (0:ℂ)) ?_) (integral_zero _ _)
  filter_upwards [hf] with z hz
  rcases le_or_gt (Real.sqrt t/10) (dist y z) with he|he
  · rw [Screen.CutHeat.kernel,χ_outer ht y z he,Complex.ofReal_zero,zero_mul,zero_mul]
  · have hh : z ∉ testing R x := by
      intro h
      have hl : dist z x ≤ R := h
      linarith only [hd,he,hl,dist_triangle y z x]
    rw [hz hh,mul_zero]

theorem quiet_insert (s : Gauge W φ m B A) (j : ℕ) {R : ℝ}
    (Q : C(UnitTorus,ℝ)) {f : UnitTorusDomain} {x : UnitTorus}
    (hf : Screen.Supported f (testing R x))
    (hq : ∀ y, dist y x ≤ R+Real.sqrt (s.grid.t (j+1))/10 → Q y = 0) :
    s.update j Q (f:UnitTorusL2) = 0 := by
  let t := s.grid.t (j+1)
  have ht := s.grid.pos (j+1)
  have hσ := div_pos ht (sq_pos_of_pos s.rolling_good.2.1.1)
  let Φ := Screen.CutHeat.operator hσ (χ_measurable t) (χ_range t)
  let g : C(UnitTorus,ℂ) := ⟨fun y => (Q y:ℂ),Complex.continuous_ofReal.comp Q.continuous⟩
  have he : Screen.multiplication Q (Φ (f:UnitTorusL2)) = 0 := by
    apply Lp.ext
    filter_upwards [quiet_heat hσ ht hf,torusMultiplication_coe g (Φ (f:UnitTorusL2)),
      Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with y hy hg hz
    change torusMultiplication g (Φ (f:UnitTorusL2)) y = _
    rw [hg,hz,Pi.zero_apply]
    change (Q y:ℂ) * Φ (f:UnitTorusL2) y = 0
    rcases le_or_gt (dist y x) (R+Real.sqrt t/10) with hd|hd
    · rw [hq y hd,Complex.ofReal_zero,zero_mul]
    · rw [show Φ (f:UnitTorusL2) y = 0 from hy hd,mul_zero]
  change Screen.correction q.setup.M t Φ (Screen.multiplication Q) (f:UnitTorusL2) = 0
  rw [Screen.correction,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,he,map_zero,smul_zero]

namespace Room
variable (h : s.Room w) (j : ℕ) (z : ℕ → Ω) (v : Input) (D : UnitTorusOperator)

theorem inactive_rate (x : UnitTorus) (hx : h.mask j z x = 0) :
    h.maskRate j z v D x = 0 := by
  let a := (m.d.spread (Real.sqrt_pos.mpr (s.grid.pos (j+1))) (h.output j z)) x +
    Shield.j₀ (m.input W s.grid ⌊A⌋₊ j (restore W z) x)
  have he : ψ a = 0 := by
    rw [h.mask_eq] at hx
    exact hx
  have hm : IsLocalMin ψ a :=
    .of_forall fun y => he.le.trans (ψ_range y).1
  change fderiv ℝ ψ a _ = 0
  rw [hm.fderiv_eq_zero,ContinuousLinearMap.zero_apply]

theorem quiet_rate {R : ℝ} {f : UnitTorusDomain} {x : UnitTorus}
    (hf : Screen.Supported f (testing R x))
    (hq : ∀ y, dist y x ≤ R+Real.sqrt (s.grid.t (j+1))/10 → h.mask j z y = 0) :
    s.update j (h.maskRate j z v D) (f:UnitTorusL2) = 0 :=
  quiet_insert s j _ hf fun y hy => h.inactive_rate j z v D y (hq y hy)

end Room

end Gauge
end Critical.Shield.Method.Vary
