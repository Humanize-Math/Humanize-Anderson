import PaperAlignment.WaveTerminal
import PaperAlignment.WaveEntries

/-! Sufficient estimates on a coupled reference kernel for one terminal
cutoff. The bound V is independent of the number of wave modes. -/
noncomputable section
namespace Critical.Waves
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000

attribute [local instance] Critical.fourier_separable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {j k : ℕ} {K : Ω → Fourier} {μ ρ : Law} {G : Four}
  {b t A E D F C : ℝ} {Z : WaveIndex (2^k) → Ω → ℝ} {s : Bounds}

theorem finite_test
    (hK : Measurable K) (hρ : P.map K = (ρ : Measure Fourier))
    (h : ScaledMoments P Z b A E D)
    (hi : ∀ p, Integrable (measured j k K p) P)
    (hf : ∀ p, (∫ x, |measured j k K p x - Z p x| ∂P) ≤ F/(scale k)^5)
    (hl : 1/(scale k)^2 ≤ b) (hu : b ≤ 1) (hV : cost A E D F ≤ s.V)
    (hG : Modes.matrixCube G (1/32)) (hs : ∀ i l, G i l = G l i)
    {e : ℝ} (hd : ∀ p ∈ directions, Integrable (diagonalError j k G p) (ρ : Measure Fourier))
    (he : ∀ p ∈ directions, (∫ x, diagonalError j k G p x ∂(ρ : Measure Fourier)) ≤ e)
    (hr : 2592 * (directions.card * e) ≤ s.R/(scale k)^2)
    (hb : 1 ≤ (s.B*scale k)*b)
    (hclock : |clock (2*Real.pi^2*Real.sqrt G.det/b)-2*Single.beta j*scale k-t| ≤ s.R*s.slow k)
    (hC : 1 ≤ C) (hL : ∀ x y, |loss j k t x-loss j k t y| ≤ C * dist x y)
    (hld : C * Paper.BL.ld μ ρ ≤ s.R/scale k) :
    s.Test j k t μ := by
  have hn : 0 < scale k := by unfold scale; positivity
  have hpos := (by positivity : 0 < 1 / (scale k)^2).trans_le hl
  have hv := measured_error hK hρ h hi hf hl hu
  refine ⟨ρ,b,Real.sqrt G.det,C,hpos,hb,?_,
    (density_error _ hG hs hd he).trans hr,
    hv.trans (div_le_div_of_nonneg_right hV (by positivity)),hclock,hC,hL,hld⟩
  have hg := TwoLoop.Return.det_control (by norm_num : (0:ℝ) ≤ 1/32) le_rfl hG
  have hq : 1/2 ≤ Real.sqrt G.det := by linarith [abs_le.mp hg]
  rw [le_div_iff₀ hpos,one_mul]
  exact hu.trans ((by norm_num : (1:ℝ) ≤ 2*(1/2:ℝ)).trans
    (mul_le_mul constant_lower hq (by norm_num) (by positivity)))

end Critical.Waves
