import FixedMass.PhysicalKernelCellPairing
import Critical.AlarmDiagonalSchur
import Critical.AlarmDiagonalHeat
import Critical.AlarmTail

/-! The radial weight is fixed at the width of the observing heat
vector. We also use the shorter physical correction at radius v ≤ w.
Only the factor v⁻² is lost there. -/
noncomputable section
namespace Critical.Shield.Alarm.Diag
open FixedMass PAM4D MeasureTheory Modes Decay
open scoped FixedMass InnerProductSpace ContinuousMap

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

theorem radial_mixed :
    ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∀ {w v : ℝ}, 0 < v → v ≤ w → w ≤ 1 →
      2*Real.pi*w ≤ 1 → ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      {H : KineticMatrix} (hH : matrixCube H (1/8)) (x : UnitTorus) (u : UnitTorusL2),
      let W := Decay.weight (screeningDistanceWeight x w κ)
      ‖W (approximate (matrixHeat G hG) (v^2) u + Screen.corr (matrixHeat H hH) (w^2) u)‖ ≤
        C / v^2 * ‖W u‖ := by
  obtain ⟨β,B,hβ,hB,h⟩ := weighted
  obtain ⟨A,hA,hψ⟩ := exists_gauge
  let κ := β/(4*A+1)
  have hk : 0 < κ := by unfold κ; positivity
  have he : 4*A*κ ≤ β := by
    have hc : (4*A+1)*κ = β := mul_div_cancel₀ _ (by positivity)
    linarith only [hc,hk]
  refine ⟨κ,2+3*B,hk,by positivity,?_⟩
  intro w v hv hvw hu hπ G hG H hH x u W
  have hw := hv.trans_le hvw
  have hl {G : KineticMatrix} (hG : matrixCube G (1/8)) (r : ℝ) (hr : 0 < r) (hrw : r ≤ w) :
      ‖W (Screen.corr (matrixHeat G hG) (r^2) u)‖ ≤ B/r^2*‖W u‖ := by
    refine h hG hr (hrw.trans hu)
      ((mul_le_mul_of_nonneg_left hrw (by positivity : 0 ≤ 2*Real.pi)).trans hπ)
      (screeningDistanceWeight x w κ) ?_ u
    intro y z
    have hh := (hψ x hw hk.le).lipschitz z y
    change |-screeningDistanceWeight x w κ z - -screeningDistanceWeight x w κ y| ≤ _ at hh
    rw [neg_sub_neg,dist_comm z y] at hh
    refine (le_abs_self _).trans (hh.trans ?_)
    rw [show 4*(A*κ/w)*dist y z = (4*A*κ/w)*dist y z by ring,
      show β*(dist y z/r) = (β/r)*dist y z by ring]
    exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right he hw.le).trans (div_le_div_of_nonneg_left hβ.le hr hrw)) dist_nonneg
  have hd := (hl hH w hw le_rfl).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hB (sq_pos_of_pos hv) (pow_le_pow_left₀ hv.le hvw 2)) (norm_nonneg _))
  have hs := hl hG v hv hvw
  rw [approximate,map_add,map_sub,map_smul,map_smul]
  refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) hd |>.trans ?_)
  rw [norm_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),Complex.norm_ofNat]
  have hi := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)
  calc
    _ ≤ 2*(v^2)⁻¹*‖W u‖ + 2*(B/v^2*‖W u‖) + B/v^2*‖W u‖ := by linarith only [hi]
    _ = _ := by ring

end Critical.Shield.Alarm.Diag
end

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

private theorem mixed_scale_error {w t α A γ R : ℝ} (hw : 0 < w) (ht : 0 < t)
    (hα : 0 < α) (hA : 0 ≤ A) (hl : α*w^2 ≤ t) :
    81*(w^2*Real.exp (-(γ*R)))/t^2 * (A*(t/2)⁻¹) ≤
      (162*A/α^3)*w⁻¹^4*Real.exp (-(γ*R)) := by
  calc
    _ = 162*A*w^2*Real.exp (-(γ*R))/t^3 := by field_simp; ring
    _ ≤ 162*A*w^2*Real.exp (-(γ*R))/(α*w^2)^3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hl 3)
    _ = _ := by field_simp; ring

theorem mixed_estimate {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {t : ℝ} (ht : 0 < t), α*w^2 ≤ t → t ≤ β*w^2 → 4*t ≤ 1 →
        ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) {H : KineticMatrix} (hH : matrixCube H (1/8))
        (x : UnitTorus),
        let f := diagonal (matrixHeat H hH) (matrixKinetic G hG) (w^2)
          (physicalHeatDomain ht x)
        ∀ R : ℝ, 0 ≤ R → ∃ g : UnitTorusL2,
          ‖f-g‖ + Real.exp (-(2*(3*γ)/3)*R)*
            ‖Decay.weight (screeningDistanceWeight x w (3*γ)) g‖ ≤ C*w⁻¹^4*Real.exp (-(γ*R)) := by
  obtain ⟨κ,U,hκ,hU,hk⟩ := radial_mixed
  obtain ⟨A,hA,hhalf⟩ := exists_physicalHeatVector_norm_le_inverse
  obtain ⟨B,hB,hh⟩ :=
    exists_norm_weighted_restricted_physicalHeatVector_le_interval (β := β) hα hκ.le
  let γ := κ/3
  have hg : 0 < γ := by unfold γ; positivity
  have he : 3*γ = κ := by unfold γ; ring
  refine ⟨162*A/α^3+U*B+1,γ,by positivity,hg,?_⟩
  intro w hw hu hπ t ht hl hb hs G hG H hH x f R hR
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
  let g := approximate a (v^2) h + Screen.corr (matrixHeat H hH) (w^2) h
  have hd : ‖f-g‖ ≤ (162*A/α^3)*w⁻¹^4*e := by
    change ‖((matrixKinetic G hG).D (physicalHeatDomain ht x) + Screen.corr (matrixHeat H hH) (w^2) h) -
     (approximate a (v^2) h + Screen.corr (matrixHeat H hH) (w^2) h)‖ ≤ _
    rw [add_sub_add_right_eq_sub]
    refine (error hG ht (by linarith only [ht,hs]) (sq_pos_of_pos hv) x).trans ?_
    have hi := hhalf (half_pos ht) (by linarith only [ht,hs]) x
    rw [hv₂]
    exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans (mixed_scale_error hw ht hα hA hl)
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
      ((hk hv hvw hu hπ hG hH x h).trans (mul_le_mul_of_nonneg_left hj (by positivity)))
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

theorem mixed_diagonal_tail {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {t : ℝ} (ht : 0 < t), α*w^2 ≤ t → t ≤ β*w^2 → 4*t ≤ 1 →
        ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) {H : KineticMatrix} (hH : matrixCube H (1/8))
        (x : UnitTorus),
        let f := diagonal (matrixHeat H hH) (matrixKinetic G hG) (w^2)
          (physicalHeatDomain ht x)
        ‖f‖ ≤ C*w⁻¹^4 ∧ ∀ R : ℝ, 0 ≤ R → Close f x (R*w) (C*w⁻¹^4*Real.exp (-(γ*R))) := by
  obtain ⟨C,γ,hC,hγ,h⟩ := Diag.mixed_estimate hα β
  refine ⟨C,γ,hC,hγ,?_⟩
  intro w hw hu hπ t ht hl hb hs G hG H hH x f
  have hk : 0 ≤ 3*γ := by positivity
  have hh := h hw hu hπ ht hl hb hs hG hH x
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
