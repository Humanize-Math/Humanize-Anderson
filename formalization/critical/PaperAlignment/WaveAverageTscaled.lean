import PaperAlignment.WaveAverageTmoments
import PaperAlignment.WaveAverageTtiny

/-! Uniform physical wave bounds at every eligible scale. The
zero-mode variance need only be bounded by A/N to apply the square
mean estimate. The two diagonal entries are measured at fixed I. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} {q : Plan β} (m : Method q.setup)

open Stay.Source.EndpointKernel Cluster MatrixSmoothing
variable [StandardBorelSpace Ω] [Nonempty Ω]


open Waves Waves.Kernel


theorem record_scaled (L B : ℝ) (hm : MovingProbes m) (hprof : m.Profiles) :
    ∀ᶠ k in atTop,
    ∀ (p : Record.Point (scale k) L) (r : Mesh q.setup (scale k) (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B (scale k) p.i)
    (ht : Fits q.setup (scale k) ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
    (hd : β ≤ 10*q.δ) (u : SectionAt r), u.s = (2*β)*scale k →
    let y := recordContact W φ m p r h ht hp hd u
    ∀ v : Reference y,
    (∀ A : ℝ, v.fixedVariance (Shield.law P) ≤ A/scale k →
      ScaledMoments (supply P) (fun i : WaveIndex (2^k) => v.offAt (momentum i))
        (v.fixedVariance (Shield.law P)) (A+1) 1 1) ∧
    (∀ i : WaveIndex (2^k), y.S*(3/2*frequency (momentum i)) ≤ 1/8) ∧
    (∀ l ∈ directions, y.S*(3/2*frequency l) ≤ 1/8 ∧
      (∫ ω, |v.diagGap l ω - ∫ x, v.diagGap l x ∂supply P| ∂supply P) ≤ 1/scale k^2) := by
  obtain ⟨B₂,C₄,h₂,h₄,H⟩ := record_moments W φ m L B hm hprof
  filter_upwards [scale_tendsto.eventually H,wave_box_cost q.beta B₂ C₄ h₄,
    wave_fixed_cost q.beta B₂ h₂] with k hn hc hf
  intro p r h ht hp hd u hu y v
  obtain ⟨hmom,hdiag⟩ := hn p r h ht hp hd u v
  have he : y.S = time (2*β*scale k) := congrArg time hu
  rw [← he] at hc hf
  have hk : 1 ≤ scale k := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hc' : ((2^k:ℕ):ℝ) = scale k := by simp [scale]
  refine ⟨?_,?_,?_⟩
  · intro A hA
    have hh := hmom (2^k) hc.1
    have hb : Reference.boxBias y (2^k) * B₂ ≤ 1/scale k^3 := by
      rw [Reference.box_bias,hc']
      exact hc.2.1
    refine moments_scaled hh ?_ ?_ ?_
    · rw [hc',add_div]
      exact add_le_add hA (hb.trans (one_div_le_one_div_of_le (zero_lt_one.trans_le hk)
        (by simpa using pow_le_pow_right₀ hk (show (1:ℕ) ≤ 3 by decide))))
    · rw [hc']; exact hc.2.2
    · rw [hc']; exact hb
  · intro i
    have hh : 3/2 * frequency (momentum i) ≤ energyBox (2^k) := by
      unfold energyBox
      linarith only [momentum_energy i]
    exact (mul_le_mul_of_nonneg_left hh y.positive.le).trans hc.1
  intro l hl
  obtain ⟨ha,hb⟩ := hf l hl
  exact ⟨ha,(hdiag l ha).trans hb⟩

end Critical.Shield.Reset.Comparison
end
