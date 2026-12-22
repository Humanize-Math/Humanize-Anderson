import Critical.ClockCutContraction

/-! Differentiability of four-point Fourier packets on a frozen-mask segment. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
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




namespace FourPoint



variable {U W : ℝ → Z → UnitTorusOperator} {l u : ℝ}

omit [MeasurableSpace Z] in
theorem sample_kernel (k : Frequencies) (z : Z) :
    sample V k z = kernelPair (V z) (torusOperatorMode 1 k.1) (torusOperatorMode 1 k.2) := by
  simp only [sample,torusOperatorKernelCoeff,torusOperatorFourierBasis_apply,kernelPair]

omit [MeasurableSpace Z] in
theorem sample_norm (k : Frequencies) (z : Z) : ‖sample V k z‖ ≤ ‖V z‖ := by
  rw [sample_kernel]
  simpa only [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul,mul_one] using
    kernelPair_norm_le (V z) (torusOperatorMode 1 k.1) (torusOperatorMode 1 k.2)

variable (μ : Measure Z) [IsProbabilityMeasure μ]

theorem continuous_four (h : Windowed U) (p q w y : Frequencies) :
    Continuous (fun t => c₄ μ (U t) p q w y) := by
  let k := ![p,q,w,y]
  let X (i : Fin 4) (t : ℝ) := sample (U t) (k i)
  have he (t : ℝ) : ![sample (U t) p,sample (U t) q,sample (U t) w,sample (U t) y] =
      (fun i => X i t) := by funext i; fin_cases i <;> rfl
  have hc (i) (z) : Continuous (fun t => X i t z) := by
    simp only [X,sample_kernel,kernelPair]
    exact continuous_const.inner ((h.cont z).clm_apply continuous_const)
  have hm (i) (t) : Measurable (X i t) := by
    simp only [X,funext (sample_kernel _)]
    exact measurable_kernelPair (h.meas t) _ _
  obtain ⟨B,hB,hb⟩ := h.bound
  simp_rw [c₄,he]
  apply continuous_iff_continuousOn_univ.mpr
  exact uvOrderedCumulant_continuousOn_of_sample_envelope (P := μ) X
    (B := fun _ => B) (fun n => integrable_const (B^n))
    (fun i z => (hc i z).continuousOn) hm fun i t _ z =>
      (sample_norm _ _).trans (hb t z)

def change (μ : Measure Z) (V D : Z → UnitTorusOperator) (p q w y : Frequencies) :=
  active μ V D p q w y + active μ V D q p w y +
    active μ V D w q p y + active μ V D y q w p

omit [IsProbabilityMeasure μ] in
theorem change_eq (p q w y : Frequencies) :
    (∑ i : Fin 4, uvOrderedCumulant μ (update
      ![sample V p,sample V q,sample V w,sample V y] i (sample D (![p,q,w,y] i)))) =
      change μ V D p q w y := by
  let F (i : Fin 4) := update ![sample V p,sample V q,sample V w,sample V y] i (sample D (![p,q,w,y] i))
  have he (i : Fin 4) : uvOrderedCumulant μ (F i) =
      uvOrderedCumulant μ ((F i) ∘ Equiv.swap 0 i) :=
    by rw [uvOrderedCumulant_reindex]
  have h₀ : F 0 = ![sample D p,sample V q,sample V w,sample V y] := by
    funext j; fin_cases j <;> rfl
  have h₁ : F 1 ∘ Equiv.swap 0 1 = ![sample D q,sample V p,sample V w,sample V y] := by
    funext j; fin_cases j <;> rfl
  have h₂ : F 2 ∘ Equiv.swap 0 2 = ![sample D w,sample V q,sample V p,sample V y] := by
    funext j; fin_cases j <;> rfl
  have h₃ : F 3 ∘ Equiv.swap 0 3 = ![sample D y,sample V q,sample V w,sample V p] := by
    funext j; fin_cases j <;> rfl
  change (∑ i, uvOrderedCumulant μ (F i)) = _
  rw [Fin.sum_univ_four,h₀,he 1,he 2,he 3,h₁,h₂,h₃]
  rfl

theorem derive (h : Force.Segment U W l u) (hx : x ∈ Ioo l u) (p q w y : Frequencies) :
    HasDerivAt (fun t => c₄ μ (U t) p q w y) (change μ (U x) (W x) p q w y) x := by
  obtain ⟨δ,hδ,hu⟩ := Metric.isOpen_iff.mp isOpen_Ioo x hx
  let k := ![p,q,w,y]
  let X (T : ℝ → Z → UnitTorusOperator) (i : Fin 4) (t : ℝ) := sample (T t) (k i)
  have hp (t : ℝ) : (fun i => X U i t) =
      ![sample (U t) p,sample (U t) q,sample (U t) w,sample (U t) y] := by
    funext i; fin_cases i <;> rfl
  have hm {T : ℝ → Z → UnitTorusOperator} (ht : Windowed T) (i) (t) : Measurable (X T i t) := by
    simp only [X,funext (sample_kernel _)]
    exact measurable_kernelPair (ht.meas t) _ _
  obtain ⟨B,_,hB⟩ := h.value.bound
  obtain ⟨C,_,hC⟩ := h.change.bound
  have he (z : Z) (t : ℝ) (_ : t ∈ Metric.ball x δ) (i) :
      ‖X U i t z‖ ≤ max B C ∧ ‖X W i t z‖ ≤ max B C :=
    ⟨(sample_norm _ _).trans ((hB t z).trans (le_max_left _ _)),
     (sample_norm _ _).trans ((hC t z).trans (le_max_right _ _))⟩
  have hd (z : Z) (t : ℝ) (ht : t ∈ Metric.ball x δ) (i) :
      HasDerivAt (fun s => X U i s z) (X W i t z) t := by
    simp only [X,sample_kernel]
    exact hasDerivAt_kernelPair (h.deriv t (hu ht) z) _ _
  have hr := uvOrderedCumulant_hasDerivAt_dominated (P := μ) (X U) (X W)
    hδ (B := fun _ => max B C) (fun n => integrable_const ((max B C)^n))
    (hm h.value) (fun i => hm h.change i x) he hd
  simp_rw [hp] at hr
  rw [show (fun a b : Fin 4 => Classical.propDecidable (a = b)) =
    (inferInstance : DecidableEq (Fin 4)) from Subsingleton.elim _ _] at hr
  exact hr.congr_deriv (change_eq μ p q w y)

end FourPoint
end Critical.TwoLoop.Physical.Character

