import PaperAlignment.SingleWaveSymmetry

/-! Polarization before taking expectations, retaining the modulus. -/
noncomputable section
namespace Critical.Readout.WaveControl
open Filter MeasureTheory Finset FixedMass PAM4D Absolute Modes Collar.Node
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance singleWavePolarFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {μ : ProbabilityMeasure Ω}
  {c : ℝ} {s : Schedule c} {r : Rates s.budget} {i : ℕ}
  {K : Ω → Fourier} {A : Ω → Hamiltonian}
local notation "C" => unitTorusL2Conjugation


def Pair (u v : UnitTorusL2) : Prop :=
  ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ (u = v ∨ (C u = u ∧ C v = v))

private theorem half_sum {u v : UnitTorusL2} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖((2:ℂ)⁻¹) • (u+v)‖ ≤ 1 ∧ ‖((2:ℂ)⁻¹) • (u-v)‖ ≤ 1 := by
  rw [norm_smul,norm_smul,norm_inv]
  norm_num
  constructor <;> linarith only [hu,hv,norm_add_le u v,norm_sub_le u v]

private theorem half_entry (u : UnitTorusL2) (T : Operator) :
    entry ((2:ℂ)⁻¹ • u) T = entry u T/4 := by
  rw [entry,entry,map_smul,inner_smul_left,inner_smul_right]
  norm_num [Complex.mul_re]
  ring

private theorem i_entry (u : UnitTorusL2) (T : Operator) :
    entry (Complex.I • u) T = entry u T := by
  rw [entry,entry,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_I,←mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]

theorem Pair.polar {u v : UnitTorusL2} (p : Pair u v) :
    ∃ a b : UnitTorusL2, C a = a ∧ ‖a‖ ≤ 1 ∧ C b = b ∧ ‖b‖ ≤ 1 ∧
      ∀ T, Transpose T → |read u v T| ≤ |entry a T|+|entry b T| := by
  have hc₂ : conj ((2:ℂ)⁻¹) = (2:ℂ)⁻¹ := by
    rw [map_inv₀,show (2:ℂ) = 1+1 from by norm_num,map_add,map_one]
  rcases p with ⟨hu,hv,rfl|⟨h₁,h₂⟩⟩
  · have hc : ‖C u‖ ≤ 1 := by
      have hh : ‖C u‖^2 = ‖u‖^2 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),
          inner_unitTorusL2Conjugation]
        exact Complex.conj_re _
      exact (le_of_sq_le_sq hh.le (norm_nonneg _)).trans hu
    obtain ⟨ha,hb⟩ := half_sum hu hc
    refine ⟨(2:ℂ)⁻¹ • (u+C u),Complex.I • ((2:ℂ)⁻¹ • (u-C u)),?_,ha,?_,?_,?_⟩
    · rw [unitTorusL2Conjugation_smul,map_add,unitTorusL2Conjugation_involutive,add_comm]
      rw [hc₂]
    · rw [unitTorusL2Conjugation_smul,unitTorusL2Conjugation_smul,
        map_sub,unitTorusL2Conjugation_involutive,Complex.conj_I,neg_smul,
        ←smul_neg,←smul_neg,neg_sub]
      rw [hc₂]
    · rwa [norm_smul,Complex.norm_I,one_mul]
    intro T ht
    rw [i_entry,half_entry,half_entry]
    apply le_trans _ (abs_add_le _ _)
    apply le_of_eq
    congr 1
    simp only [entry,read,map_add,map_sub,inner_add_left,inner_add_right,
      inner_sub_left,inner_sub_right,Complex.add_re,Complex.sub_re]
    linarith only [congrArg Complex.re (ht u u)]
  · obtain ⟨ha,hb⟩ := half_sum hu hv
    refine ⟨(2:ℂ)⁻¹ • (u+v),(2:ℂ)⁻¹ • (u-v),?_,ha,?_,hb,?_⟩
    · rw [unitTorusL2Conjugation_smul,map_add,h₁,h₂]
      rw [hc₂]
    · rw [unitTorusL2Conjugation_smul,map_sub,h₁,h₂]
      rw [hc₂]
    intro T ht
    rw [half_entry,half_entry]
    apply le_trans _ (abs_sub _ _)
    apply le_of_eq
    congr 1
    have hh := ht u v
    rw [h₁,h₂] at hh
    simp only [entry,read,map_add,map_sub,inner_add_left,inner_add_right,
      inner_sub_left,inner_sub_right,Complex.add_re,Complex.sub_re]
    linarith only [congrArg Complex.re hh]

end Critical.Readout.WaveControl
