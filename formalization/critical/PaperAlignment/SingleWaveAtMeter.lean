import PaperAlignment.SingleWavePrefix

/-! Spectral return on a general recorded band. -/
noncomputable section
namespace Critical.Readout
open Filter MeasureTheory Finset FixedMass PAM4D Absolute Modes
open scoped FixedMass InnerProductSpace
local instance singleWaveAtMeterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 85000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {c D a : ℝ} {d : LocalPlan c} (e : d.Wave) {j : ℕ}
  {x : Record.Band φ W (scale j) D d.t a}
  (meter : Meter d.rates j x) {k : ℕ}

theorem Meter.spectral_kernel {v : Schedule c} {rr : Rates v.budget}
    {b : Record.Band φ W (scale j) D rr.t a} (y : Meter rr j b) (hz : Real.log 10 ≤ 4*(rr.t*scale j) ∧
      2*(rr.t*scale j) ≤ -Real.log (v.r j)) :
    ∃ (K : Ω × ℝ → Fourier), Measurable K ∧
      (normalProduct P : Measure (Ω × ℝ)).map K = (b.p.law φ W : Measure Fourier) ∧
    ∃ E : Set (Ω × ℝ), MeasurableSet E ∧
      (normalProduct P : Measure (Ω × ℝ)).real E ≤ rr.B*Real.exp ((-rr.t/2)*scale j) ∧
      ∀ ω ∉ E, ∃ U V : Operator, K ω = kernel16 U ∧
        U.adjoint = U ∧ V.adjoint = V ∧ IsDomainInverse (y.left.A ω) V ∧
        ‖U-V‖ ≤ rr.tolerance j := by
  obtain ⟨E,hE,hp,hg⟩ := y.source.recover hz.1 hz.2
  exact ⟨b.spec.model.X,b.spec.model.measurable,b.spec.model.law,E,hE,hp,hg⟩

theorem Meter.wave_levels (ht : Collar.Node.Small e.scheme j)
    (htotal : e.activity.C * scale j * e.activity.perLevel j ≤ e.rates.liftCost j)
    (hi : 4 ≤ scale j) (hc : x.layers.loss.K ≤ d.loss.K)
    (hm : meter.m < k) (hk : k ≤ x.layers.k)
    (hcells : ∀ f₀ : RealVector, ∀ a ∈ Finset.range d.s.n, ∀ b ∈ Finset.range d.s.n,
        ∀ i, meter.m ≤ i → i < k → ∃ o : ActiveRadius e.scheme.β (scale j),
          ∀ t ∈ Set.Icc (0:ℝ) 1, Nonempty (WaveMask f₀ e.activity j o
            (waveMean f₀ e.scheme j (normalProduct P) x.layers i (a+1) (b+1)) t)) :
    ∀ (f : RealVector), ∀ a ∈ range e.scheme.n, ∀ b ∈ range e.scheme.n,
      err (normalProduct P : Measure (Ω × ℝ))
        (waveObs f e.scheme j meter.left.A (a+1) (b+1))
        (waveObs f e.scheme j (x.atLayer k).A (a+1) (b+1)) ≤ e.rates.liftCost j := by
  intro f a ha b hb
  have hc : x.layers.loss.K * scale j ≤ e.activity.C * scale j :=
    mul_le_mul_of_nonneg_right (hc.trans (le_max_left _ _)) (scale_pos j).le
  exact wave_lift (b := e.activity) (p := x.layers) (m := meter.m) (μ := normalProduct P)
    (j := a) (k := b) (stop := k) (i := j) f hm.le hk hc hi ht htotal (hcells f a ha b hb)

end Critical.Readout
