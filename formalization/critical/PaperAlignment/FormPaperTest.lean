import PaperAlignment.FormProfileError
import FixedMass.RareWeightedL2Bound

/-! The exact weighted test class of the selection lemma, with no
compact-support condition and no input L² certificate. -/
noncomputable section
namespace Critical.Shield.Alarm.Weighted
open FixedMass PAM4D MeasureTheory Filter Set
open scoped ENNReal FixedMass InnerProductSpace Topology
set_option maxHeartbeats 850000

structure PaperTest where
  f : C(Coordinates 4,ℝ)
  vanishes : Tendsto (fun x => (1+‖x‖)^12*‖f x‖) (cocompact (Coordinates 4)) (𝓝 0)

namespace PaperTest
variable (u : PaperTest)

def size := rareWeightedProbeNorm u.f

theorem point (x : Coordinates 4) : (1+‖x‖)^12*‖u.f x‖ ≤ u.size := by
  let g (y : Coordinates 4) := (1+‖y‖)^12*‖u.f y‖
  have hc : Continuous g := ((continuous_const.add continuous_norm).pow 12).mul u.f.continuous.norm
  have ht : {x | g x < 1} ∈ cocompact (Coordinates 4) :=
    u.vanishes.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨K,hK,hs⟩ := mem_cocompact.mp ht
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have h : BddAbove (range g) := by
    refine ⟨max A 1,?_⟩
    rintro _ ⟨y,rfl⟩
    by_cases hy : y ∈ K
    · exact (le_abs_self (g y)).trans ((show |g y| ≤ A from hA y hy).trans (le_max_left _ _))
    exact le_trans (le_of_lt (show g y < 1 from hs hy)) (le_max_right _ _)
  exact le_csSup h (mem_range_self x)

theorem nonneg : 0 ≤ u.size := by
  exact le_trans (by positivity) (u.point 0)

theorem square_integrable : MemLp u.f 2 volume := by
  have hI := integrable_one_add_norm (μ := (volume : Measure (Coordinates 4)))
    (r := 24) (by norm_num [Module.finrank_pi_fintype])
  apply (memLp_two_iff_integrable_sq u.f.continuous.aestronglyMeasurable).2
  refine (hI.const_mul (u.size^2)).mono' (u.f.continuous.pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  have h := pow_le_pow_left₀ (by positivity) (u.point x) 2
  rw [mul_pow,← pow_mul] at h
  rw [norm_pow,Real.rpow_neg (by positivity : 0 ≤ 1+‖x‖),← div_eq_mul_inv]
  have he : (1+‖x‖)^(24:ℝ) = (1+‖x‖)^(24:ℕ) := by norm_cast
  rw [he,le_div_iff₀ (by positivity),mul_comm]
  exact h

def asL2 : EuclideanRealL2 := u.square_integrable.toLp u.f

theorem bounded : BoundedTest u.asL2 u.size :=
  ⟨u.f,u.square_integrable.coeFn_toLp,u.point⟩

end PaperTest

def PaperError (S : ℕ → RealOp) (h : EuclideanRealL2) (t η : ℕ → ℝ) : Prop :=
  ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ j (u v : PaperTest),
    let H := rareEuclideanHeatAtTime (t j)
    ‖⟪S j u.asL2,v.asL2⟫_ℝ-(∫ x,h x*(H u.asL2 x*H v.asL2 x))‖ ≤
      C*(η j)^2*((j:ℝ)+1)^p*u.size*v.size

theorem UniformError.paper {S : ℕ → RealOp} {h : EuclideanRealL2} {t η : ℕ → ℝ}
    (hu : UniformError S h t η) : PaperError S h t η := by
  obtain ⟨C,p,hC,h⟩ := hu
  exact ⟨C,p,hC,fun j u v => h j _ _ _ _ u.bounded v.bounded⟩

end Critical.Shield.Alarm.Weighted
