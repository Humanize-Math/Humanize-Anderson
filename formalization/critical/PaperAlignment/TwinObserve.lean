import PaperAlignment.TwinTransfer
import PaperAlignment.WaveAverageTdiag
import PaperAlignment.WaveClockShift

/-! Reconstruction uses the ten nonzero momenta and the zero-mode mean.
The two integrations in the variance both use the observed limiting law. -/
noncomputable section
namespace Critical.Twin
open PAM4D FixedMass MeasureTheory Readout Waves Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

def mean (μ : Law) (j k : ℕ) (p : Grid 4) :=
  ∫ x, diag j k p x ∂(μ : Measure Fourier)

def matrix (μ : Law) (j k : ℕ) : Four :=
  reconstruct (fun p => mean μ j k 0 - mean μ j k p)

def clippedVariance (μ : Law) (j k : ℕ) :=
  two (μ : Measure Fourier) (diag j k 0)

def Y (μ : Law) (j k : ℕ) :=
  centerClock (matrix μ j k) (clippedVariance μ j k)

def reading (μ : Law) (j k : ℕ) :=
  Waves.clock (Y μ j k) - 2*Single.beta j*scale k

theorem coordinates (μ : Law) (j k : ℕ) :
    (∀ i l, matrix μ j k i l = matrix μ j k l i) ∧
    ∀ p ∈ directions, coord (matrix μ j k) p = mean μ j k 0 - mean μ j k p :=
  ⟨reconstruct_symmetric _, fun _ hp => coord_reconstruct _ hp⟩

theorem unique_matrix (μ : Law) (j k : ℕ) {G : Four} (hs : ∀ i l, G i l = G l i)
    (h : ∀ p ∈ directions, coord G p = mean μ j k 0 - mean μ j k p) :
    G = matrix μ j k := by
  have he (p : Grid 4) (hp : p ∈ directions) :
      |coord G p - (mean μ j k 0 - mean μ j k p)| ≤ 0 := by rw [h p hp,sub_self,abs_zero]
  ext i l
  have hu := reconstruct_error (f:=coord G) (g:=fun p => mean μ j k 0 - mean μ j k p)
    (fun n => he _ (mem_one n)) (fun n m hnm => he _ (mem_pair n m hnm)) i l
  rw [reconstruct_exact hs] at hu
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hu)

open Shield Shield.Reset Trajectory.FirstContact
variable {Ω : Type} [MeasurableSpace Ω] {β : ℝ} {y : Contact (Space Ω) β}
  (v : Reference y) (Q : ProbabilityMeasure (Space Ω)) {j k : ℕ}
  {K : Space Ω → Fourier} {ρ μ : Law} {M : ℝ}
local notation "μ₀" => (Q : Measure (Space Ω))

theorem observation
    (hM : 1 ≤ M) (hp : ∀ l ∈ insert (0 : Grid 4) directions, diagPrice j k l ≤ M)
    (hf : M*Paper.BL.ld μ ρ ≤ 1/(scale k)^3)
    (hK : Measurable K) (hρ : (μ₀).map K = (ρ : Measure Fourier))
    (hfit : ∀ l ∈ directions, y.S*(3/2*frequency l) ≤ 1/8)
    (hread : ∀ l : Grid 4, y.S*(3/2*frequency l) ≤ 1/8 →
      Absolute.err μ₀ (diag j k l ∘ K) (v.measureAt 1 l) ≤ 1/(scale k)^3)
    (hX : MemLp (v.measureAt 1 0) 2 μ₀)
    (hI : Integrable (fun ω => |v.measureAt 1 0 ω - ∫ x, v.measureAt 1 0 x ∂μ₀|^6) μ₀)
    (h6 : (∫ ω, |v.measureAt 1 0 ω - ∫ x, v.measureAt 1 0 x ∂μ₀|^6 ∂μ₀) ≤
      (scale k)^(-(5/2):ℝ)) :
    (∀ i l, |matrix μ j k i l - v.fixedTensor Q i l| ≤ 4/(scale k)^3) ∧
    |clippedVariance μ j k - v.fixedVariance Q| ≤
      4/(scale k)^3+64*(scale k)^(-(5/2):ℝ) := by
  have h₀ : y.S*(3/2*frequency 0) ≤ 1/8 := by
    rw [show frequency 0 = 0 by simp [frequency,gridPoint]]
    norm_num
  have hz := diag_transfer hM (hp 0 (Finset.mem_insert_self _ _)) hf hK hρ
    (v.measure_integrable Q 0) (hread _ h₀)
  constructor
  · have he (p : Grid 4) (hl : p ∈ directions) :
        |(mean μ j k 0 - mean μ j k p) - ∫ x, v.diagGap p x ∂μ₀| ≤ 4/(scale k)^3 := by
      have hh := diag_transfer hM (hp p (Finset.mem_insert_of_mem hl)) hf hK hρ
        (v.measure_integrable Q p) (hread _ (hfit p hl))
      unfold Reference.diagGap mean
      rw [integral_sub (v.measure_integrable Q 0) (v.measure_integrable Q p),sub_sub_sub_comm]
      exact ((abs_sub _ _).trans (add_le_add hz.1 hh.1)).trans_eq (by ring)
    exact reconstruct_error (fun n => he _ (mem_one n))
      (fun n m hnm => he _ (mem_pair n m hnm))
  · have hh := (truncation hX hI).trans (mul_le_mul_of_nonneg_left h6 (by norm_num))
    exact ((abs_sub_le _ _ _).trans (add_le_add hz.2 hh)).trans_eq (by ring)

end Critical.Twin
end
