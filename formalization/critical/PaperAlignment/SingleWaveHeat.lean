import PaperAlignment.SingleWavePolar
import PaperAlignment.WaveAverageRatio

/-! The precise heat and Fourier normalization of the two probes. -/
noncomputable section
namespace Critical.Readout.WaveControl
open Filter MeasureTheory Finset FixedMass PAM4D Absolute Modes Collar.Node
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance singleWaveHeatFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {μ : ProbabilityMeasure Ω}
  {c : ℝ} {s : Schedule c} {r : Rates s.budget} {i : ℕ}
  {K : Ω → Fourier} {A : Ω → Hamiltonian}

open Waves
local notation "E" => torusOperatorMode 1
def halfCos (k : Grid 4) := ((2:ℂ)⁻¹) • cosine k

theorem pair_diag (k : Grid 4) : Pair (E k) (E k) :=
  ⟨((torusOperatorMode_orthonormal 1).norm_eq_one k).le,
    ((torusOperatorMode_orthonormal 1).norm_eq_one k).le,Or.inl rfl⟩

theorem pair_off (k : Grid 4) : Pair (halfCos k) zeroMode := by
  refine ⟨?_,((torusOperatorMode_orthonormal 1).norm_eq_one 0).le,
    Or.inr ⟨?_,Waves.Kernel.zero_real⟩⟩
  · have hh : ‖E k + E (-k)‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [(torusOperatorMode_orthonormal 1).norm_eq_one,
        (torusOperatorMode_orthonormal 1).norm_eq_one]
      norm_num
    have hc : ‖cosine k‖ ≤ 2 := by
      rw [cosine,norm_smul,norm_inv,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ?_)).trans hh
      exact Real.le_sqrt_of_sq_le (by norm_num)
    rw [halfCos,norm_smul,norm_inv]
    norm_num
    linarith
  · have h₂ : conj ((2:ℂ)⁻¹) = (2:ℂ)⁻¹ := by
      rw [map_inv₀,show (2:ℂ) = 1+1 from by norm_num,map_add,map_one]
    rw [halfCos,unitTorusL2Conjugation_smul,h₂,Waves.Kernel.cos_real]

theorem half_read (k : Grid 4) (T : Operator) :
    2 * read (halfCos k) zeroMode T = read (cosine k) zeroMode T := by
  rw [read,read,halfCos,inner_smul_left]
  norm_num [Complex.mul_re]
  ring

theorem diagonal_heat (s : Schedule c) (i : ℕ) (k : Grid 4) (T : Operator) :
    Real.exp ((s.r i)^2*(1+frequency k)) *
      read ((s.data i).P (E k)) ((s.data i).P (E k)) T = read (E k) (E k) T := by
  have hh : (s.data i).P (E k) =
      (Real.exp (-((s.r i)^2/2)*(1+frequency k)):ℂ) • E k := Phalf_mode (s.hr i) k
  rw [hh,read,read,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,←mul_assoc,←mul_assoc,
    ←Real.exp_add,←Real.exp_add]
  ring_nf
  simp

theorem off_heat (s : Schedule c) (i : ℕ) (k : Grid 4) (T : Operator) :
    Real.exp ((s.r i)^2*(1+frequency k/2)) *
      read ((s.data i).P (halfCos k)) ((s.data i).P zeroMode) T =
        read (halfCos k) zeroMode T := by
  let z := Real.exp (-((s.r i)^2/2)*(1+frequency k))
  have hh : (s.data i).P (E k) = (z:ℂ) • E k := Phalf_mode (s.hr i) k
  have he : (s.data i).P (E (-k)) = (z:ℂ) • E (-k) := by
    have hf : massiveFrequency 1 (-k) = massiveFrequency 1 k := by
      simp [massiveFrequency,periodicFrequency,squareSum,gridPoint]
    exact (Phalf_mode (s.hr i) (-k)).trans (by rw [hf]; rfl)
  have hc : (s.data i).P (halfCos k) = (z:ℂ) • halfCos k := by
    rw [halfCos,cosine,map_smul,←Complex.coe_smul,map_smul,Complex.coe_smul,map_add,hh,he,←smul_add,
      smul_comm ((Real.sqrt 2)⁻¹:ℝ),smul_comm ((2:ℂ)⁻¹)]
    simp only [Complex.coe_smul]
  have h₀ : (s.data i).P zeroMode = (Real.exp (-((s.r i)^2)/2):ℂ) • zeroMode :=
    Phalf_heat (s.hr i)
  rw [hc,h₀,read,read,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,←mul_assoc,←mul_assoc]
  unfold z
  rw [←Real.exp_add,←Real.exp_add]
  ring_nf
  simp

end Critical.Readout.WaveControl
