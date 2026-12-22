import PaperAlignment.SingleWaveSample
import PaperAlignment.SingleWaveGather
import Critical.JointIdentification

/-! Part II, §19. A common coupling up to the wave cap. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Readout Shield Shield.Method
open scoped FixedMass
local instance singleWaveInputFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (d : LocalPlan (q.rate/2))

theorem wave_input (e : d.Wave) :
    ∀ᶠ j in atTop, ∀ (z : Record.Box) (l : (q.point j z).Layers φ W d.C d.s.β)
      (y : ℝ) (h : LocalReading d (q.point j z) l y) (k : ℕ),
      h.m < k → k ≤ l.k →
      (∀ j', k = j'+1 → (l.layer j').t ≤ (e.scheme.d j)^2 ∧
        (e.scheme.d j)^2 ≤ (1+10*l.δ/2)*(l.layer j').t) →
      (∀ i ω, Collar.Node.Reflects ((l.layer i).start.A ω)) →
      (∀ f₀ : RealVector, ∀ a ∈ Finset.range d.s.n, ∀ b ∈ Finset.range d.s.n,
        ∀ i, h.m ≤ i → i < k → ∃ o : ActiveRadius e.scheme.β (scale j),
          ∀ t ∈ Set.Icc (0:ℝ) 1, Nonempty (WaveMask f₀ e.activity j o
            (waveMean f₀ e.scheme j (normalProduct P) l i (a+1) (b+1)) t)) →
      ∃ K : Ω × ℝ → Fourier, Measurable K ∧
        (normalProduct P : Measure (Ω × ℝ)).map K = ((q.point j z).law φ W : Measure Fourier) ∧
        Nonempty (WaveControl e.rates j (normalProduct P) K (l.layer k).start.A) := by
  filter_upwards [d.eventually_ready,q.band_parameters φ W d.limits,
    d.choice.eventually,e.radius,Collar.Node.small e.scheme,e.activity.total,
    scale_tendsto.eventually (eventually_ge_atTop (4:ℝ))]
    with j hr hp hz hs ht htotal hi z l y h k hm hk hcap hreal hcells
  let x := q.band φ W d.limits j z l (hp z)
  let meter : Meter d.rates j x := {
    m := h.m
    rate := le_rfl
    budget := d.budget
    size := d.size
    distance := h.run hr
    allowance := d.allowance h.gap
    matrix := fun m n => (h.matrix m n).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.gap (by norm_num)) (by norm_num))
    evolution := h.evolution }
  exact Meter.wave_control (x := x) (k := k) e meter hz hs ht htotal hi h.count hm hk hcap hreal hcells

end Critical.Trajectory.Chart
