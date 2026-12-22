import PaperAlignment.WaveAverageEntries

/-! Reconstruction of the unsmoothed off-diagonal entry. -/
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

theorem cos_integral (k : WaveIndex n) (u : ℝ) {g : Edge → ℂ} (hg : Integrable g νₑ) :
    (∫ z, legTest k u z * g z ∂νₑ) =
    (u:ℂ)*((Real.sqrt 2)⁻¹:ℂ) *
      ((∫ z, conj (mode (momentum k) z.1)*g z ∂νₑ) +
       (∫ z, conj (mode (-momentum k) z.1)*g z ∂νₑ)) := by
  let p := momentum k
  have hj (q : Grid 4) : Integrable (fun z => conj (mode q z.1)*g z) νₑ :=
    weighted (m:=fun z : Edge => conj (mode q z.1))
      (Complex.continuous_conj.measurable.comp ((mode_cont q).measurable.comp measurable_fst))
      (H := 1) (fun z => by rw [Complex.norm_conj,mode_norm]) hg
  rw [← integral_add (hj (momentum k)) (hj (-momentum k)),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  change (u:ℂ)*test p z.1*g z = _
  rw [← test_real,test_as_modes,map_mul,map_inv₀,Complex.conj_ofReal,map_add]
  ring

theorem cos_split (p : Grid 4) (f : UnitTorusL2) :
    ⟪cosine p,f⟫_ℂ = ((Real.sqrt 2)⁻¹:ℂ) *
      (⟪torusOperatorMode 1 p,f⟫_ℂ + ⟪torusOperatorMode 1 (-p),f⟫_ℂ) := by
  rw [cosine,← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,Complex.ofReal_inv,inner_add_left]

namespace Width
variable {y} (w : Width y) (hr : ∀ ω, PreservesReal (y.field ω))
include hr

theorem raw_wave (k : WaveIndex n) :
    Represents νₑ w.raw (Z y k) (legTest k (w.undo (momentum k))) := by
  intro ω
  rw [cos_integral k _ (w.raw_sample ω),w.raw_constant,w.raw_constant,w.multiplier_even,
    show ((Z y k ω):ℂ) = ⟪cosine (momentum k),y.field ω zeroMode⟫_ℂ from
      real_pair (hr ω) (cos_real (momentum k)),cos_split]
  have h : (w.undo (momentum k):ℂ)*(w.multiplier (momentum k):ℂ) = 1 := by
    rw [← Complex.ofReal_mul,w.undo_mul,Complex.ofReal_one]
  rw [← mul_add,← mul_assoc,mul_right_comm (w.undo (momentum k):ℂ),h,one_mul]

theorem zero_read (Q : ProbabilityMeasure Ω) :
    Represents νₑ (w.centered Q) (centeredU y Q 0) (fun _ => 1) :=
  w.recenter Q (w.raw_zero hr) measurable_const (A := 1) (fun _ => by simp)

theorem wave_read (hs : Covariant Q y.unsmoothed) (k : WaveIndex n)
    (hu : |w.undo (momentum k)| ≤ 2) :
    Represents νₑ (w.centered Q) (Z y k) (legTest k (w.undo (momentum k))) := by
  have hz := w.off_mean hs (w.raw_wave hr k) hu
  simpa only [hz,sub_zero] using w.recenter Q (w.raw_wave hr k)
    (leg_cont _ _).measurable (leg_price k hu)
end Width

end Kernel
end Critical.Waves
end
