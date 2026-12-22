import Critical.ClockFrozenIntegrate

/-! Differentiation of the expected diagonal and of its real constant-mode variance. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Frozen
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}

open Quadrature Trajectory.Body LinearFlow.Meter
variable {d : Modes.Sample Z} {b v : Trajectory.Body} {M t : ℝ}
local notation "πₖ" => Trajectory.Body.kinetic

variable {F H : ℝ → Z → ℝ} {Y : Z → ℝ}

theorem BoundedChange.variance (hf : BoundedChange F) (μ : Measure Z) [IsProbabilityMeasure μ]
    (hd : ∀ z, HasDerivAt (fun u => F u z) (Y z) 0) :
    HasDerivAt (fun u => ProbabilityTheory.variance (F u) μ)
      (2*∫ z, (F 0 z - ∫ w, F 0 w ∂μ) * Y z ∂μ) 0 := by
  obtain ⟨hi,h₁⟩ := hf.average μ hd
  have he (z) : HasDerivAt (fun u => F u z * F u z) (2 * (F 0 z * Y z)) 0 := by
    convert (hd z).mul (hd z) using 1
    ring
  obtain ⟨hp,h₂⟩ := (hf.mul hf).average μ he
  have hx : Integrable (fun z => F 0 z * Y z) μ := by
    have hu := hp.const_mul (1/2:ℝ)
    exact hu.congr (.of_forall fun z => by dsimp only;ring)
  have heq : ∀ᶠ u in 𝓝 0, ProbabilityTheory.variance (F u) μ =
      (∫ z, F u z * F u z ∂μ) - (∫ z, F u z ∂μ)*(∫ z, F u z ∂μ) := by
    filter_upwards [hf.moment μ] with u hu
    simp only [ProbabilityTheory.variance_def' hu,sq,Pi.mul_apply]
  refine ((h₂.sub (h₁.mul h₁)).congr_of_eventuallyEq heq).congr_deriv ?_
  simp only [sub_mul,integral_sub hx (hi.const_mul _),integral_const_mul]
  ring

theorem bounded_entry {u a : Coordinates.Kinetic} (h : Secure d t u M)
    (hu : ‖u‖ < 1/8) (k : Grid 4) :
    BoundedChange (fun s z => LinearFlow.Meter.entry (torusOperatorMode 1 k) (reaction d t (u+s • a) z)) := by
  obtain ⟨C,hC,hc⟩ := local_change (screen_jet h.positive hu a)
  have hm := h.amount
  have hh (T : UnitTorusOperator) : |LinearFlow.Meter.entry (torusOperatorMode 1 k) T| ≤ ‖T‖ := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]
    exact (T.le_opNorm _).trans (by rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one])
  refine ⟨max (2*M) (2*M*C*M),by positivity,?_⟩
  filter_upwards [secure_near h hu a,hc] with s hs hh'
  refine ⟨(obs k).measurable.comp hs.measurable,fun z =>
    ⟨((hh _).trans (hs.solve z).2).trans (le_max_left _ _),?_⟩⟩
  have he := hh (reaction d t (u+s • a) z-reaction d t u z)
  have heq (A B : UnitTorusOperator) : LinearFlow.Meter.entry (torusOperatorMode 1 k) (A-B) =
      LinearFlow.Meter.entry (torusOperatorMode 1 k) A - LinearFlow.Meter.entry (torusOperatorMode 1 k) B := map_sub (obs k) A B
  rw [heq] at he
  simp only [zero_smul,add_zero] at hh' ⊢
  refine he.trans ?_
  rw [resolvent_sub (hs.solve z).1 (h.solve z).1]
  refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul (hs.solve z).2 ((norm_sub_rev _ _).le.trans hh'.2) (norm_nonneg _)
      (by positivity))) (h.solve z).2 (norm_nonneg _) (by positivity)).trans ?_)
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (le_max_right _ (2*M*C*M)) (abs_nonneg s))

theorem bounded_ordinary {u a : Coordinates.Kinetic} (h : Secure d t u M)
    (hu : ‖u‖ < 1/8) (k : Grid 4) :
    BoundedChange (fun s => ordinary d t (u+s • a) k) := by
  have hr := BoundedChange.scalar (Z:=Z) (ref_deriv h.positive u a 0 k (by simpa using hu.le))
  change BoundedChange (fun s z => ordinary d t (u+s • a) k z)
  simp only [ordinary,LinearFlow.Meter.diagonal,sq]
  exact ((hr.mul hr).mul (bounded_entry h hu k)).sub hr

variable (h : Secure d (radiusTime x) (πₖ b) M) (g : LinearFlow.Meter.Frame d (πₖ b))
    (hb : ‖πₖ b‖ < 1/8)
include h g hb

theorem mean_derivative (μ : Measure Z) [IsProbabilityMeasure μ]
    (v : Trajectory.Body) (m : Grid 4) :
    HasDerivAt (fun u : ℝ => ∫ z,
      ordinary d (radiusTime x) (πₖ b+u • πₖ v) m z ∂μ)
      (meanDot μ (field d x b) (G b) (G (b+v)-G b) x m) 0 :=
  ((bounded_ordinary h hb m).average μ (entry_derivative h g hb v m)).2

theorem variance_derivative (μ : Measure Z) [IsProbabilityMeasure μ] (v : Trajectory.Body) :
    HasDerivAt (fun u : ℝ =>
      ProbabilityTheory.variance (ordinary d (radiusTime x) (πₖ b+u • πₖ v) 0) μ)
      (varianceDot μ (field d x b) (G b) (G (b+v)-G b) x) 0 := by
  have hh := (bounded_ordinary h hb 0).variance μ (entry_derivative h g hb v 0)
  simp only [zero_smul,add_zero,read h g] at hh
  exact hh

end Critical.TwoLoop.Physical.Frozen
