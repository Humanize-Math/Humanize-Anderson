import PaperAlignment.WaveHeatGrowth

/-! Uniform costs after undoing the two heat factors. -/
noncomputable section
namespace Critical.Waves
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 250000


namespace Growth

open Single
variable {j k : ℕ} {x : ℝ}

private theorem cosine_bound (p : Grid 4) : ‖cosine p‖ ≤ 2 := by
  rw [cosine,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have he : 1 ≤ Real.sqrt 2 := by
    exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ he)).trans ?_
  refine (norm_add_le _ _).trans ?_
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one,(torusOperatorMode_orthonormal 1).norm_eq_one]
  norm_num

theorem normalized (j : ℕ) :
    ∀ᶠ k in atTop, ∀ p : Grid 4, Small j k p →
      diagPrice j k p ≤ (size j k)^38 ∧ offPrice j k p ≤ (size j k)^38 := by
  filter_upwards [probes j,low_fixed j 0,(grows j).eventually (eventually_ge_atTop 2),
    (grows j).eventually (eventually_ge_atTop (Real.exp 1))] with k hp hz hx he
  intro p h
  let x := size j k
  have hx' : 1 ≤ x := (by norm_num : (1:ℝ) ≤ 2).trans hx
  have hx₀ : 0 ≤ x := zero_le_one.trans hx'
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := heat_bounds h
  obtain ⟨h₀,_,h₆,_⟩ := heat_bounds hz
  have hK := h₃.trans ((mul_le_mul_of_nonneg_right hx hx₀).trans_eq (sq x).symm)
  have hZ := h₆.trans ((mul_le_mul_of_nonneg_right hx hx₀).trans_eq (sq x).symm)
  have hk : ((heat (upper j k) p)⁻¹)^2 ≤ x^4 :=
    (pow_le_pow_left₀ (by positivity) hK 2).trans_eq (by ring)
  have hs : x^37+x^37 ≤ x^38 := by
    rw [← two_mul,show x^38=x*x^37 by ring]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  have hh (u v : UnitTorusL2) (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2) :
      0 ≤ probePrice j k u v ∧ probePrice j k u v ≤ x^32 :=
    ⟨(abs_nonneg _).trans ((probe_priced j k u v).bound 0),hp u v hu hv⟩
  have hu : ‖torusOperatorMode 1 p‖ ≤ 2 := ((torusOperatorMode_orthonormal 1).norm_eq_one p).trans_le
    (by norm_num)
  constructor
  · obtain ⟨h₇,h₈⟩ := hh _ _ hu hu
    unfold diagPrice
    dsimp only
    rw [abs_of_nonneg (by positivity : 0 ≤ (heat (upper j k) p)⁻¹ ^2 *
        Real.exp ((radius j k)^2*(1+frequency p))),abs_neg,abs_of_nonneg (by positivity)]
    refine (add_le_add ?_ ?_).trans hs
    · exact (mul_le_mul (mul_le_mul hk (h₄.trans he) (by positivity) (by positivity))
        h₈ h₇ (by positivity)).trans_eq (by ring)
    · exact ((mul_le_of_le_one_right (sq_nonneg _) h₂).trans hk).trans
        (pow_le_pow_right₀ hx' (by decide))
  · obtain ⟨h₇,h₈⟩ := hh _ zeroMode (cosine_bound p) (by rw [zeroMode_unit]; norm_num)
    rw [offPrice,abs_of_pos (by positivity),div_eq_mul_inv,mul_inv]
    have hr := mul_le_mul (h₅.trans he) (mul_le_mul hK hZ (by positivity) (by positivity))
      (by positivity) hx₀
    exact ((mul_le_mul hr h₈ h₇ (by positivity)).trans_eq
      (show x * (x^2*x^2)*x^32=x^37 by ring)).trans (pow_le_pow_right₀ hx' (by decide))

end Growth
end Critical.Waves
