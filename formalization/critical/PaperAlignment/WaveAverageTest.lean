import PaperAlignment.WaveAverageOrbit

/-! The covariance diagonal and the fourth cumulant for real Fourier probes. -/
noncomputable section
namespace Critical.Waves
namespace Kernel
open PAM4D FixedMass MeasureTheory Filter Stay.Source.EndpointKernel
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

open Trajectory.FirstContact.Contact
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "νₑ" => endpointVolume
local notation "ρ₂" => (endpointVolume.prod endpointVolume)
variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {V : Ω → Edge → ℂ} {n : ℕ}
local notation "μ" => (Q : Measure Ω)

def legTest (k : WaveIndex n) (w : ℝ) (p : Edge) : ℂ :=
  (w:ℂ) * test (momentum k) p.1

theorem leg_cont (k : WaveIndex n) (w : ℝ) : Continuous (legTest k w) :=
  continuous_const.mul ((test_cont _).comp continuous_fst)

theorem leg_price (k : WaveIndex n) {w : ℝ} (hw : |w| ≤ 2) (p : Edge) :
    ‖legTest k w p‖ ≤ 4 := by
  rw [legTest,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul hw (test_norm _ _) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem pair_test (k l : WaveIndex n) (u v : ℝ) (p : Two) :
    (∫ z, two (legTest k u) (legTest l v) (moveTwo z p)) =
    if k=l then ((u*v*phase k p.1.1 p.2.1:ℝ):ℂ) else 0 := by
  have he (z : UnitTorus) : two (legTest k u) (legTest l v) (moveTwo z p) =
      ((u:ℂ)*v) * (test (momentum k) (p.1.1+z) * test (momentum l) (p.2.1+z)) := by
    simp only [two,legTest,moveTwo,move,map_mul,Complex.conj_ofReal,test_real]
    rw [add_comm z,add_comm z]
    ring
  simp_rw [he,integral_const_mul,test_product]
  split <;> simp only [Complex.ofReal_mul,mul_zero]

theorem covariance_formula (hs : StationaryField Q V) (hr : Regular νₑ Q V)
    {X Y : Ω → ℝ} {k l : WaveIndex n} {u v : ℝ}
    (hX : Represents νₑ V X (legTest k u)) (hY : Represents νₑ V Y (legTest l v))
    (hu : |u| ≤ 2) (hv : |v| ≤ 2) :
    Complex.ofReal (∫ ω, X ω * Y ω ∂μ) =
      ∫ p, (if k=l then ((u*v*phase k p.1.1 p.2.1:ℝ):ℂ) else 0) * cov Q V p ∂ρ₂ := by
  have hb (p : Two) : ‖two (legTest k u) (legTest l v) p‖ ≤ 4*4 := by
    rw [two,norm_mul,Complex.norm_conj]
    exact mul_le_mul (leg_price _ hu _) (leg_price _ hv _) (norm_nonneg _) (by norm_num)
  have hc : Measurable (two (legTest k u) (legTest l v)) :=
    (Complex.continuous_conj.measurable.comp ((leg_cont _ _).measurable.comp measurable_fst)).mul
      ((leg_cont _ _).measurable.comp measurable_snd)
  rw [second_test hr hX hY (leg_cont _ _) (leg_cont _ _) hb,average_covariance hs hr hc hb]
  simp_rw [pair_test]

theorem orthogonal (hs : StationaryField Q V) (hr : Regular νₑ Q V)
    {X Y : Ω → ℝ} {k l : WaveIndex n} {u v : ℝ}
    (hX : Represents νₑ V X (legTest k u)) (hY : Represents νₑ V Y (legTest l v))
    (hu : |u| ≤ 2) (hv : |v| ≤ 2) (hkl : k≠l) :
    (∫ ω, X ω * Y ω ∂μ) = 0 := by
  apply Complex.ofReal_injective
  rw [covariance_formula hs hr hX hY hu hv]
  simp [hkl]

end Kernel
end Critical.Waves
end
