import Critical.TangentStartCouple

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartGaussianFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartGaussianTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {v a b d t p c γ : ℝ}

open Ward Shield.RollingNoise.Six
open scoped NNReal ENNReal
local notation "ν" => (volume : Measure UnitTorus)


variable {W}

theorem Couples.power (h : Couples W X f) :
    eLpNorm X 128 μ ≤ ENNReal.ofReal (32*‖f‖) := by
  obtain ⟨v,w,he,ht⟩ := h
  have hv : ‖v‖ ≤ ‖f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ht] with x hx
    simpa [hx] using Complex.abs_re_le_norm (f x)
  have hw : ‖w‖ ≤ ‖f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ht] with x hx
    simpa [hx] using Complex.abs_im_le_norm (f x)
  have hu (u : RealTorusL2) (hb : ‖u‖ ≤ ‖f‖) :
      eLpNorm (fun z => ‖W.evaluate u z‖) 128 μ ≤ ENNReal.ofReal (16*‖f‖) := by
    rw [eLpNorm_norm]
    have hh := whiteNoise_terminal_eLpNorm_nat_le W u 128
    norm_num at hh
    exact hh.trans (ENNReal.ofReal_le_ofReal (by
      rw [show Real.sqrt 256 = 16 from (Real.sqrt_eq_iff_mul_self_eq (by norm_num)
        (by norm_num)).mpr (by norm_num)]
      gcongr))
  rw [show (32:ℝ)*‖f‖ = 16*‖f‖+16*‖f‖ by ring,ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans ?_ ((eLpNorm_add_le (W.measurable_evaluate v).norm.aestronglyMeasurable
    (W.measurable_evaluate w).norm.aestronglyMeasurable
    (by norm_num : (1:ℝ≥0∞) ≤ 128)).trans (add_le_add (hu v hv) (hu w hw)))
  apply eLpNorm_mono_ae
  filter_upwards [he] with z hz
  rw [hz,Pi.add_apply,Real.norm_of_nonneg (by positivity)]
  simpa only [mixed,mix,lift,norm_mul,Complex.norm_I,Complex.norm_real,one_mul] using
    norm_add_le (W.evaluate v z : ℂ) (Complex.I*(W.evaluate w z : ℂ))

private theorem inner_eq (u : H) : ⟪u,u⟫_ℂ = ((‖u‖^2:ℝ):ℂ) :=
  (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).trans (Complex.ofReal_pow _ _).symm

theorem diagonal_norm (s : Finset I) (j : I) (a : I → ℂ) :
    ‖∑ k ∈ s, a k • torusOperatorMode 1 (k-j)‖^2 = ∑ k ∈ s, ‖a k‖^2 := by
  classical
  rw [← Complex.ofReal_inj,← inner_eq,Complex.ofReal_sum,sum_inner]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [inner_sum,Finset.sum_eq_single_of_mem k hk,inner_eq,
    norm_smul,(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one]
  intro l _ hl
  rw [inner_smul_left,inner_smul_right,
    (torusOperatorMode_orthonormal 1).inner_eq_zero (show k-j ≠ l-j from
      fun h => hl (sub_left_inj.mp h).symm),mul_zero,mul_zero]

def weight (s : ℝ) (k : I) := 1+s*frequency k

theorem freq_nonneg (k : I) : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem weight_one {s : ℝ} (hs : 0 < s) (k : I) : 1 ≤ weight s k :=
  le_add_of_nonneg_right (mul_nonneg hs.le (freq_nonneg k))

theorem weight_diff {s : ℝ} (hs : 0 < s) (j k : I) :
    s*frequency (j-k) ≤ 2*(weight s j*weight s k) := by
  have hh : frequency (j-k) ≤ 2*frequency j + 2*frequency k := by
    unfold frequency
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h : periodicFrequency 1 (j-k) i = periodicFrequency 1 j i-periodicFrequency 1 k i := by
      simp only [periodicFrequency,gridPoint,Pi.sub_apply]
      push_cast
      ring
    change (periodicFrequency 1 (j-k) i)^2 ≤ 2*(periodicFrequency 1 j i)^2+2*(periodicFrequency 1 k i)^2
    rw [h]
    nlinarith only [sq_nonneg (periodicFrequency 1 j i+periodicFrequency 1 k i)]
  unfold weight
  nlinarith only [mul_le_mul_of_nonneg_left hh hs.le,
    mul_nonneg (sq_nonneg s) (mul_nonneg (freq_nonneg j) (freq_nonneg k))]

end Critical.Trajectory.FirstContact.Outer.Start
