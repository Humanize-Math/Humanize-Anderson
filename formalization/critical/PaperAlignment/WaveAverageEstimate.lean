import PaperAlignment.WaveAverageDiagwaves
import PaperAlignment.WaveEntries

/-! Transport of the physical diagonal bias and the two reconstruction
errors to the fitted kinetic coordinates. -/
noncomputable section
namespace Critical.Waves
namespace Kernel
open PAM4D FixedMass MeasureTheory Filter Stay.Source.EndpointKernel
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

open Trajectory.FirstContact Trajectory.FirstContact.Contact Modes Readout
open Stay RealAxis RealAxis.HeatSymbol
attribute [local instance] Critical.fourier_separable
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "νₑ" => endpointVolume
local notation "ρ₂" => (endpointVolume.prod endpointVolume)
variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} {Q : ProbabilityMeasure Ω}
  {n : ℕ} (y : Contact Ω δ)
local notation "μ₀" => (Q : Measure Ω)

open Seed
namespace Width
variable {y} (w : Width y) {B : ℝ} (hs : Covariant Q y.unsmoothed)
  (hr : ∀ ω, PreservesReal (y.field ω))
include w hs hr

theorem difference_L2 (p : Grid 4) :
    MemLp (fun ω => U y 0 ω - U y p ω) 2 μ₀ := by
  let X (ω : Ω) := U y 0 ω - U y p ω
  let m := ∫ ω, X ω ∂μ₀
  let a := difference p (w.undo p)
  have ha : Continuous a := difference_cont _ _
  have hx : Represents νₑ (w.centered Q) (fun ω => X ω - m) a :=
    w.recenter Q (w.difference_raw hr p) ha.measurable (difference_bound _ _)
  have hc : MemLp (fun ω => X ω - m) 4 μ₀ :=
    (w.field hs).four hx ha.measurable (difference_bound _ _) (by positivity)
  have hh : MemLp (fun ω => (X ω - m)+m) 2 μ₀ :=
    (hc.mono_exponent (by norm_num : (2:ENNReal) ≤ 4)).add (memLp_const m)
  simpa only [X,sub_add_cancel] using hh

theorem difference_L1 (p : Grid 4) (hw : w.t*(3/2*frequency p) ≤ 1/2)
    (hB : Weighted Q (w.centered Q) (Real.sqrt y.S) B) {b D : ℝ}
    (hd : |(∫ ω, U y 0 ω - U y p ω ∂μ₀) - b| ≤ D) :
    (∫ ω, |(U y 0 ω - U y p ω) - b| ∂μ₀) ≤
      Real.sqrt (price p ^2 * y.S^2 * B) + D :=
  (abs_cost (w.difference_L2 hs hr p) hd).trans
    (add_le_add (Real.sqrt_le_sqrt (w.diagwaves hs hr p hw hB)) le_rfl)

end Width

variable {j k : ℕ} {p : Grid 4} {F E : ℝ} {M : Four} {K : Ω → Fourier} {ρ : Law}

theorem diagonal_transfer (T : Grid 4 → Ω → ℝ) (hK : Measurable K) (hρ : (μ₀).map K = (ρ : Measure Fourier))
    (hX : MemLp (fun ω => T 0 ω - T p ω) 2 μ₀)
    (hE : (∫ ω, |(T 0 ω - T p ω) - coord M p| ∂μ₀) ≤ E)
    (hi : ∀ q ∈ ({0,p} : Finset (Grid 4)),
      Integrable (fun ω => |diag j k q (K ω) - T q ω|) μ₀)
    (hf : ∀ q ∈ ({0,p} : Finset (Grid 4)),
      (∫ ω, |diag j k q (K ω) - T q ω| ∂μ₀) ≤ F) :
    Integrable (diagonalError j k M p) (ρ : Measure Fourier) ∧
    (∫ x, diagonalError j k M p x ∂(ρ : Measure Fourier)) ≤ 2*F+E := by
  have hc : Continuous (diagonalError j k M p) :=
    (((diag_continuous j k 0).sub (diag_continuous j k p)).sub continuous_const).abs
  have h₀ := hi 0 (by simp)
  have h₁ := hi p (by simp)
  have h₂ := ((hX.integrable one_le_two).sub (integrable_const (coord M p))).abs
  let f := diagonalError j k M p ∘ K
  have hm : Measurable f := hc.measurable.comp hK
  have hh (ω : Ω) : ‖f ω‖ ≤ |diag j k 0 (K ω) - T 0 ω| +
      |diag j k p (K ω) - T p ω| + |(T 0 ω - T p ω) - coord M p| := by
    change ‖|(diag j k 0 (K ω) - diag j k p (K ω)) - coord M p|‖ ≤ _
    rw [Real.norm_eq_abs,abs_abs,show (diag j k 0 (K ω) - diag j k p (K ω)) - coord M p =
      (diag j k 0 (K ω) - T 0 ω - (diag j k p (K ω) - T p ω)) +
        ((T 0 ω - T p ω) - coord M p) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have ht := (h₀.add h₁).add h₂
  have hu : Integrable f μ₀ := ht.mono' hm.aestronglyMeasurable (.of_forall hh)
  rw [← hρ,integrable_map_measure hc.aestronglyMeasurable hK.aemeasurable,
    integral_map hK.aemeasurable hc.aestronglyMeasurable]
  refine ⟨hu, (integral_mono hu ht ?_).trans ?_⟩
  · intro ω
    exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hh ω)
  erw [integral_add (h₀.add h₁) h₂,integral_add h₀ h₁,two_mul]
  exact add_le_add (add_le_add (hf 0 (by simp)) (hf p (by simp))) hE

end Kernel
end Critical.Waves
end
