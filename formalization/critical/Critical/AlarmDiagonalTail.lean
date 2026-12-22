import Critical.AlarmDiagonalWeight
import FixedMass.PhysicalKernelCellPairing

/-! Exponential localization of the complete anisotropic screened
diagonal on a heat vector. On a ball of radius Rw, choose the auxiliary
squared radius w² exp(-κ R/3). The approximation and weighted errors
then have the same decay exponent. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Decay
open scoped FixedMass InnerProductSpace ContinuousMap

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

namespace Diag

private theorem scale_error {w t α A γ R : ℝ} (hw : 0 < w) (ht : 0 < t)
    (hα : 0 < α) (hA : 0 ≤ A) (hl : α*w^2 ≤ t) :
    81*(w^2*Real.exp (-(γ*R)))/t^2 * (A*(t/2)⁻¹) ≤
      (162*A/α^3)*w⁻¹^4*Real.exp (-(γ*R)) := by
  calc
    _ = 162*A*w^2*Real.exp (-(γ*R))/t^3 := by field_simp; ring
    _ ≤ 162*A*w^2*Real.exp (-(γ*R))/(α*w^2)^3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hl 3)
    _ = _ := by field_simp; ring

theorem estimate {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {t : ℝ} (ht : 0 < t), α*w^2 ≤ t → t ≤ β*w^2 → 4*t ≤ 1 →
        ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (x : UnitTorus),
        let f := diagonal (matrixHeat G hG) (matrixKinetic G hG) (w^2)
          (physicalHeatDomain ht x)
        ∀ R : ℝ, 0 ≤ R → ∃ g : UnitTorusL2,
          ‖f-g‖ + Real.exp (-(2*(3*γ)/3)*R)*
            ‖Decay.weight (screeningDistanceWeight x w (3*γ)) g‖ ≤ C*w⁻¹^4*Real.exp (-(γ*R)) := by
  obtain ⟨κ,U,hκ,hU,hk⟩ := radial_bound
  obtain ⟨A,hA,hhalf⟩ := exists_physicalHeatVector_norm_le_inverse
  obtain ⟨B,hB,hh⟩ :=
    exists_norm_weighted_restricted_physicalHeatVector_le_interval (β := β) hα hκ.le
  let γ := κ/3
  have hg : 0 < γ := by unfold γ; positivity
  have he : 3*γ = κ := by unfold γ; ring
  refine ⟨162*A/α^3+U*B+1,γ,by positivity,hg,?_⟩
  intro w hw hu hπ t ht hl hb hs G hG x f R hR
  let h := physicalHeatVector ht x
  let e := Real.exp (-(γ*R))
  let v := Real.sqrt (w^2*e)
  have h₀ : 0 < e := Real.exp_pos _
  have hv : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have hv₂ : v^2 = w^2*e := Real.sq_sqrt (by positivity)
  have hvw : v ≤ w := Real.sqrt_le_iff.mpr ⟨hw.le,
    mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hg.le hR)))⟩
  let a := matrixHeat G hG
  let g := approximate a (v^2) h + Screen.corr a (w^2) h
  have hd : ‖f-g‖ ≤ (162*A/α^3)*w⁻¹^4*e := by
    change ‖((matrixKinetic G hG).D (physicalHeatDomain ht x) + Screen.corr a (w^2) h) -
     (approximate a (v^2) h + Screen.corr a (w^2) h)‖ ≤ _
    rw [add_sub_add_right_eq_sub]
    refine (error hG ht (by linarith only [ht,hs]) (sq_pos_of_pos hv) x).trans ?_
    have hi := hhalf (half_pos ht) (by linarith only [ht,hs]) x
    rw [hv₂]
    exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans (scale_error hw ht hα hA hl)
  have hj : ‖Decay.weight (screeningDistanceWeight x w κ) h‖ ≤ B*w⁻¹^2 := by
    have hh' := hh hw ht hu (by linarith only [ht,hs]) hl hb x Set.univ MeasurableSet.univ
    rwa [restrictedTorusL2_univ] at hh'
  have hz : Real.exp (-(2*κ/3)*R)*‖Decay.weight (screeningDistanceWeight x w κ) g‖ ≤ U*B*w⁻¹^4*e := by
    have hp : Real.exp (-(2*κ/3)*R) = e^2 := by
      unfold e γ
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
      ring
    refine (mul_le_mul_of_nonneg_left
      ((hk hv hvw hu hπ hG x h).trans (mul_le_mul_of_nonneg_left hj (by positivity)))
      (Real.exp_pos _).le).trans_eq ?_
    rw [hv₂,hp]
    field_simp
    ring
  refine ⟨g,?_⟩
  rw [he]
  have hi : 0 ≤ w⁻¹^4*e := by positivity
  change _ ≤ (162*A/α^3+U*B+1)*w⁻¹^4*e
  linarith only [hd,hz,hi]

end Diag

theorem diagonal_tail {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {t : ℝ} (ht : 0 < t), α*w^2 ≤ t → t ≤ β*w^2 → 4*t ≤ 1 →
        ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (x : UnitTorus),
        let f := diagonal (matrixHeat G hG) (matrixKinetic G hG) (w^2)
          (physicalHeatDomain ht x)
        ‖f‖ ≤ C*w⁻¹^4 ∧ ∀ R : ℝ, 0 ≤ R → Close f x (R*w) (C*w⁻¹^4*Real.exp (-(γ*R))) := by
  obtain ⟨C,γ,hC,hγ,h⟩ := Diag.estimate hα β
  refine ⟨C,γ,hC,hγ,?_⟩
  intro w hw hu hπ t ht hl hb hs G hG x f
  have hk : 0 ≤ 3*γ := by positivity
  have hh := h hw hu hπ ht hl hb hs hG x
  constructor
  · obtain ⟨g,hg⟩ := hh 0 le_rfl
    simp only [mul_zero,neg_zero,Real.exp_zero,one_mul,mul_one] at hg
    have ht' : ‖f‖ ≤ ‖f-g‖ + ‖g‖ := by
      simpa only [sub_add_cancel] using norm_add_le (f-g) g
    refine ht'.trans ?_
    exact (add_le_add le_rfl (norm_le_radially_weighted hw hu hk x g)).trans hg
  · intro R hR
    obtain ⟨g,hg⟩ := hh R hR
    obtain ⟨p,hp,_,he⟩ := close_source (f := g) (x := x) hw hu hk R
      (le_refl ‖Decay.weight (screeningDistanceWeight x w (3*γ)) g‖)
    exact close_of_inside hp ((norm_sub_le_norm_sub_add_norm_sub f g p).trans
      ((add_le_add le_rfl he).trans hg))

end Critical.Shield.Alarm
