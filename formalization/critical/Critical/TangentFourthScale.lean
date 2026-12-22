import FixedMass.PhysicalLocalComparisonGeometry
import Critical.TangentFourthShape

noncomputable section
namespace Critical.TwoLoop.Return.Difference.Fourth
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovFourthScaleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
variable {ε τ C D A B T R : ℝ} {F G : I → ℂ} {Q : KineticMatrix}

local notation "χ" => compactTorusCharacter 1

theorem Shape.absolute (h : Shape ε R D T F) (k : I) : ‖F k‖ ≤ T := by
  obtain ⟨f,_,he,_,hi,_⟩ := h.witness
  rw [he]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [norm_mul,compactTorusCharacter_norm,mul_one] using hi

theorem Shape.square (h : Shape ε R D T F) (s : Finset I) :
    (∑ k ∈ s, ‖F k‖^2) ≤ D*T^2/ε^4 := by
  obtain ⟨f,hf,he,_,hi,hb⟩ := h.witness
  let g : C(UnitTorus,ℂ) := ⟨f,hf⟩
  let u := g.toLp 2 ν ℂ
  have hc : ⇑u =ᵐ[ν] f := ContinuousMap.coeFn_toLp ν g
  have hx (k : I) : F k = ⟪torusOperatorFourierBasis 1 k,u⟫_ℂ := by
    rw [he,torusOperatorFourierBasis_apply,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hc,torusOperatorMode_coe (L := 1) k] with y hy hk
    rw [RCLike.inner_apply,hy,hk,character]
  simp_rw [hx]
  refine ((torusOperatorFourierBasis 1).orthonormal.sum_inner_products_le u).trans ?_
  have hu : ‖u‖^2 = (∫ y, ‖f y‖^2) := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner u u)]
    apply integral_congr_ae
    filter_upwards [hc] with y hy
    rw [hy,← norm_sq_eq_re_inner (𝕜 := ℂ)]
  rw [hu]
  refine (integral_mono ((hf.norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ((hf.norm.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).const_mul (D*T/ε^4))
    (fun y => (sq _).trans_le (mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)))).trans ?_
  rw [integral_const_mul]
  have hc' := h.cap
  have ht := h.size
  exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ D*T/ε^4)).trans_eq (by ring)

def amplitude (m : UnitTorusMollifier) (ε : ℝ) (k : I) :=
  transform m (ε • periodicFrequency 1 k)

def height (m : UnitTorusMollifier) :=
  ((mollifierStencil 4 m.radius).card:ℝ) * |m.bound|

theorem amplitude_shape (m : UnitTorusMollifier) (hp : 0 < ε) (hu : ε ≤ 1)
    (hr : m.radius ≤ R) (hd : height m ≤ D) : Shape ε R D 1 (amplitude m ε) := by
  obtain ⟨f,hf,hn,hi⟩ := m.exists_periodizedKernel hp
  have he (y) : ‖(f y : ℂ)‖ = f y := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn y)]
  refine ⟨zero_le_one,m.radius_nonneg.trans hr,
    le_trans (by unfold height; positivity) hd,fun y => (f y : ℂ),
    Complex.continuous_ofReal.comp f.continuous,?_,?_,?_,?_⟩
  · intro k
    simp_rw [amplitude,hf]
    exact (mollifier_integral m k hp).symm
  · intro y hy
    simp only [hf,m.periodizedDilation_zero_of_far hp y
      ((mul_le_mul_of_nonneg_left hr hp.le).trans_lt hy),Complex.ofReal_zero]
  · simpa only [he] using hi.le
  · intro y
    rw [Complex.norm_real,Real.norm_eq_abs,hf,mul_one]
    have hs (x) (hx : m.radius < ‖x‖) : realMollifierDilation4 ε m.φ x = 0 :=
      realMollifierDilation4_support hp m.support x
        ((mul_le_of_le_one_left m.radius_nonneg hu).trans_lt hx)
    refine (torusRealMollifier_abs_le le_rfl m.radius_nonneg hs
      (realMollifierDilation4_abs_bound hp m.bounded) y).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left (le_abs_self m.bound)
      (Nat.cast_nonneg _)).trans hd) (by positivity)

end Critical.TwoLoop.Return.Difference.Fourth

