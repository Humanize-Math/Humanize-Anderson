import PaperAlignment.FormUnitWeak
import PaperAlignment.FormUnitStrong
import PaperAlignment.FormUnitError

/-! The changing fundamental cube is built into the Euclidean dilation, including zero extension. -/
noncomputable section
namespace Critical.Form.Units
open FixedMass PAM4D MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3000


variable {a L M : ℝ} (ha : 0 < a) (h : a*M = L)

include ha h

theorem cube (x : X) : a • x ∈ centeredFundamentalCell4 L ↔ x ∈ centeredFundamentalCell4 M := by
  unfold centeredFundamentalCell4
  simp only [Set.mem_pi,Set.mem_univ,forall_const,Set.mem_Ico,Pi.smul_apply,smul_eq_mul]
  rw [← h,show -(a*M)/2 = a*(-M/2) by ring,mul_div_assoc]
  simp only [mul_le_mul_iff_of_pos_left ha,mul_lt_mul_iff_of_pos_left ha]

theorem rescale [Fact (0 < L)] [Fact (0 < M)] (u : UnitTorusL2) :
    dilate ha (rareCenteredUnitRealification L u) = rareCenteredUnitRealification M u := by
  apply Lp.ext
  refine (dilate_coe ha (rareCenteredUnitRealification_coe L u)).trans
    (Filter.EventuallyEq.trans (.of_forall fun x => ?_) (rareCenteredUnitRealification_coe M u).symm)
  rw [scaled]
  have hL : 0 < L := Fact.out
  have hM : 0 < M := Fact.out
  have he : L⁻¹*a = M⁻¹ := by rw [← h]; field_simp
  by_cases hx : x ∈ centeredFundamentalCell4 M
  · rw [indicator_of_mem ((cube ha h x).mpr hx),indicator_of_mem hx,smul_smul,he,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul,← mul_assoc,← mul_pow,mul_comm a,he]
  · rw [indicator_of_not_mem (mt (cube ha h x).mp hx),indicator_of_not_mem hx,mul_zero]

end Critical.Form.Units
