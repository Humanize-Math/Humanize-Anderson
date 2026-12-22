import PaperAlignment.WaveBareCombine

/-! A common coupling readout for every mollifier and every regularity.
The tests in it do not contain the reference law or a calibration table. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

open Single Trajectory.Chart
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {Y : Type*} [MeasurableSpace Y]
  {Q : ProbabilityMeasure Y}
  {V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y)}

def thetaIn (t : ℝ) (x : Fourier) : ℝ :=
  (decoderIn t (fun z => (Waves.thetaReading z, (0:ℝ))) x).1

theorem thetaIn_borel (t : ℝ) : Measurable (thetaIn t) :=
  (measurable_decoderIn t (Waves.measurable_theta.prodMk measurable_const)).fst

theorem read_order {t : ℝ} (ht : 0 < t) (θ m : ℝ)
    (h : Waves.Accurate (criticalLaw φ W θ m) θ) :
    ∀ᵐ x ∂(orderLaw t (criticalLaw φ W θ m) : Measure Fourier), thetaIn t x = θ := by
  rw [orderLaw,ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (orderSample_measurable t).aemeasurable
    (thetaIn_borel t (measurableSet_singleton θ))).mpr
  filter_upwards [Waves.read_theta h, (family φ W (θ-correction φ)).support m] with x hx hx'
  rw [thetaIn,decoderIn_sample (hx'.2 t ht)]
  exact hx

theorem separate_orders {θ m θ' m' : ℝ}
    (h : Waves.Accurate (criticalLaw φ W θ m) θ)
    (h' : Waves.Accurate (criticalLaw ψ V θ' m') θ') (hne : θ ≠ θ')
    {t : ℝ} (ht : 0 < t) :
    (orderLaw t (criticalLaw φ W θ m) : Measure Fourier) ⟂ₘ
      (orderLaw t (criticalLaw ψ V θ' m') : Measure Fourier) := by
  refine ⟨thetaIn t ⁻¹' {θ'},thetaIn_borel t (measurableSet_singleton _),?_,?_⟩
  · have hn : ∀ᵐ x ∂(orderLaw t (criticalLaw φ W θ m) : Measure Fourier), thetaIn t x ≠ θ' :=
      (read_order ht θ m h).mono fun _ hx => hx.symm ▸ hne
    simpa only [ae_iff,not_not,Set.preimage,Set.mem_singleton_iff] using hn
  · exact ae_iff.mp (read_order ht θ' m' h')

theorem order_joint (h : KernelRecovers (criticalLaw φ W) (decoder φ W))
    {u m v n : ℝ} (hne : (u,m) ≠ (v,n)) {t : ℝ} (ht : 0 < t) :
    (orderLaw t (laws φ W u m) : Measure Fourier) ⟂ₘ
    (orderLaw t (laws φ W v n) : Measure Fourier) := by
  have hc : (u+correction φ,m) ≠ (v+correction φ,n) := by
    intro he
    have hh := Prod.mk.inj he
    exact hne (Prod.ext (add_right_cancel hh.1) hh.2)
  simpa only [inOrder,criticalLaw,corrected,add_sub_cancel_right] using
    (h.2.2.1 t ht).2 hc

end Critical.Shape
