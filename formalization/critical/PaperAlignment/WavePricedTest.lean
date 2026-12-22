import PaperAlignment.WavePriceLoss

/-! Terminal comparison with a prescribed cost for the bounded test.
All integrability conditions on measured entries follow from this construction. -/
noncomputable section
namespace Critical.Waves
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 250000

attribute [local instance] Critical.fourier_separable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {j k : ℕ} {K : Ω → Fourier} {μ ρ : Law} {G : Four}
  {b t A E D F : ℝ} {Z : WaveIndex (2^k) → Ω → ℝ} {s : Bounds}

theorem measured_integrable (hK : Measurable K) (j k : ℕ) (p : WaveIndex (2^k)) :
    Integrable (measured j k K p) P := by
  refine (integrable_const (offPrice j k (momentum p))).mono'
    (((offDiag_continuous j k (momentum p)).measurable.comp hK).aestronglyMeasurable)
    (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact (off_priced j k (momentum p)).bound (K x)

theorem diagonal_integrable (ρ : Law) (G : Four) (j k : ℕ) (p : Grid 4) :
    Integrable (diagonalError j k G p) (ρ : Measure Fourier) := by
  have hh (q : Grid 4) : Integrable (diag j k q) (ρ : Measure Fourier) := by
    refine (integrable_const (diagPrice j k q)).mono'
      (diag_continuous j k q).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (diag_priced j k q).bound x
  exact (((hh 0).sub (hh p)).sub (integrable_const (coord G p))).abs

theorem priced_test
    (hK : Measurable K) (hρ : P.map K = (ρ : Measure Fourier))
    (h : ScaledMoments P Z b A E D)
    (hf : ∀ p, (∫ x, |measured j k K p x - Z p x| ∂P) ≤ F/(scale k)^5)
    (hl : 1/(scale k)^2 ≤ b) (hu : b ≤ 1) (hV : cost A E D F ≤ s.V)
    (hG : Modes.matrixCube G (1/32)) (hs : ∀ i l, G i l = G l i)
    {e : ℝ}
    (he : ∀ p ∈ directions, (∫ x, diagonalError j k G p x ∂(ρ : Measure Fourier)) ≤ e)
    (hr : 2592 * (directions.card * e) ≤ s.R/(scale k)^2)
    (hb : 1 ≤ (s.B*scale k)*b)
    (hclock : |clock (2*Real.pi^2*Real.sqrt G.det/b)-2*Single.beta j*scale k-t| ≤ s.R*s.slow k)
    (hld : lossPrice j k * Paper.BL.ld μ ρ ≤ s.R/scale k) :
    s.Test j k t μ := by
  exact finite_test hK hρ h (measured_integrable hK j k) hf hl hu hV hG hs
    (fun p _ => diagonal_integrable ρ G j k p) he hr hb hclock
    (le_max_left _ _) (loss_price j k t) hld

end Critical.Waves
