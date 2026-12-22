import PaperAlignment.WaveAverageTdiag
import PaperAlignment.WavePricedTest

/-! Feed the two wave estimates into the finite-cutoff test. The actual
matrix is the ten-entry reconstruction, with no error in its mean. -/
noncomputable section
namespace Critical.Shield.Reset.Reference
open PAM4D FixedMass MeasureTheory Waves Readout Trajectory.FirstContact
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {β : ℝ} {y : Contact (Space Ω) β}
  (v : Reference y) (Q : ProbabilityMeasure (Space Ω)) {j k : ℕ}
  {K : Space Ω → Fourier} {ρ μ : Law} {A t : ℝ} {s : Waves.Bounds}
local notation "μ₀" => (Q : Measure (Space Ω))

theorem fixed_priced_test
    (hV : cost (A+1) 1 1 1 ≤ s.V) (hR : 2592*(directions.card:ℝ)*3 ≤ s.R)
    (hN : s.B ≤ scale k) (hA : A ≤ scale k)
    (hK : Measurable K) (hρ : (μ₀).map K = (ρ : Measure Fourier))
    (hm : ScaledMoments μ₀ (fun i : WaveIndex (2^k) => v.offAt (momentum i))
      (v.fixedVariance Q) (A+1) 1 1)
    (hw : ∀ i : WaveIndex (2^k), y.S*(3/2*frequency (momentum i)) ≤ 1/8)
    (hd : ∀ l ∈ directions, y.S*(3/2*frequency l) ≤ 1/8 ∧
      (∫ ω, |v.diagGap l ω - ∫ x, v.diagGap l x ∂μ₀| ∂μ₀) ≤ 1/scale k^2)
    (hread : ∀ l : Grid 4, y.S*(3/2*frequency l) ≤ 1/8 →
      Absolute.err μ₀ (offDiag j k l ∘ K) (v.offAt l) ≤ 1/scale k^5 ∧
      Absolute.err μ₀ (diag j k l ∘ K) (v.measureAt 1 l) ≤ 1/scale k^2)
    (hlo : 1/(s.B*scale k) ≤ v.fixedVariance Q) (hup : v.fixedVariance Q ≤ A/scale k)
    (hG : Modes.matrixCube (v.fixedTensor Q) (1/32))
    (hclock : |clock (2*Real.pi^2*Real.sqrt (v.fixedTensor Q).det/v.fixedVariance Q)-
      2*Single.beta j*scale k-t| ≤ s.R*s.slow k)
    (hld : lossPrice j k * Paper.BL.ld μ ρ ≤ 1/scale k) : s.Test j k t μ := by
  have hn : 0 < scale k := by unfold scale;positivity
  have hB := zero_lt_one.trans_le s.hB
  have hl := one_div_le_one_div_of_le (mul_pos hB hn)
    (show s.B*scale k ≤ scale k^2 by rw [sq];gcongr)
  have hc : 1 ≤ (directions.card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (show directions.Nonempty from ⟨_,mem_one 0⟩)
  have hr : 1 ≤ s.R := by linarith only [hc,hR]
  refine priced_test (F:=1) (e:=3/scale k^2) hK hρ hm (fun i => (hread _ (hw i)).1)
    (hl.trans hlo) (hup.trans ((div_le_iff₀ hn).mpr (by rwa [one_mul]))) hV hG
    (v.fixed_symmetric Q) ?_ ?_ ((div_le_iff₀' (by positivity)).mp hlo) hclock
    (hld.trans (div_le_div_of_nonneg_right hr hn.le))
  · intro l hl'
    have h₀ : y.S*(3/2*frequency 0) ≤ 1/8 := by
      rw [show frequency 0 = 0 by simp [frequency,gridPoint]]
      norm_num
    have hh : ∀ a ∈ ({0,l} : Finset (Grid 4)),
        Absolute.err μ₀ (diag j k a ∘ K) (v.measureAt 1 a) ≤ 1/scale k^2 := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact (hread _ h₀).2
      rw [Finset.mem_singleton.mp ha]
      exact (hread l (hd l hl').1).2
    exact (v.fixed_diagonal_error Q hl' hK hρ hh (hd l hl').2).trans_eq (by ring)
  · rw [← mul_div_assoc,← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_right hR (sq_nonneg _)

end Critical.Shield.Reset.Reference
end