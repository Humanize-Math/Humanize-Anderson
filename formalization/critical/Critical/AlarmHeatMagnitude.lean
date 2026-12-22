import Critical.AlarmResponse
import FixedMass.PhysicalKernelCellPairing

/-! Uniform heat-vector estimates on the physical scale. The bound
depends on ellipticity and the screening gap only, even when the bare
potential is large. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 2200

open Modes Readout

private theorem heat_domain :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {t : ℝ} (ht : 0 < t), 2*t ≤ 1 → ∀ x : UnitTorus,
      ‖physicalHeatVector ht x‖ ≤ B*t⁻¹ ∧
        ‖torusFreeGenerator 1 (physicalHeatDomain ht x)‖ ≤ 35*B*t⁻¹^2 := by
  obtain ⟨B,hB,h⟩ := exists_physicalHeatVector_norm_le_inverse
  refine ⟨B,hB,?_⟩
  intro t ht hs x
  have ht' : t ≤ 1 := by linarith
  have h₀ := h ht ht' x
  have h₁ := h (half_pos ht) (by linarith) x
  have h₂ := (h (add_pos ht ht) (by linarith) x).trans
    (mul_le_mul_of_nonneg_left (inv_anti₀ ht (le_add_of_nonneg_right ht.le)) hB)
  have he := norm_bareDomainOperator_physicalHeatDomain_sub_difference (m := 1) ht ht x
  have hh : bareDomainOperator 1 = torusFreeGenerator 1 := by simp [bareDomainOperator]
  rw [hh,Complex.ofReal_one,one_smul] at he
  have hf : ‖physicalHeatDifference ht ht x‖ ≤ t⁻¹*(B*t⁻¹+B*t⁻¹) := by
    rw [physicalHeatDifference,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add h₀ h₂)) (by positivity)
  have h₃ : B*t⁻¹ ≤ B*t⁻¹^2 := by
    rw [sq,← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (one_le_inv₀ ht |>.mpr ht')
  have h₄ := he.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  rw [show 16*t/t^2*(B*(t/2)⁻¹) = 32*B*t⁻¹^2 by field_simp; ring] at h₄
  have h₅ := (norm_sub_norm_le _ _).trans h₄
  have h₆ := (norm_add_le _ _).trans (add_le_add h₀ hf)
  exact ⟨h₀,by linarith only [h₃,h₅,h₆]⟩

private theorem corr_norm (a : RealAxis.HeatSymbol) {t : ℝ} (ht : 0 < t) :
    ‖Screen.corr a t‖ ≤ t⁻¹ := by
  have hh (s : ℝ) : ‖a.L s‖ ≤ (RealAxis.HeatSymbol.time s)⁻¹ := by
    unfold RealAxis.HeatSymbol.L
    exact torusFourierMultiplier_norm_le _ _ _
  simpa only [Screen.corr,RealAxis.HeatSymbol.time,neg_neg,Real.exp_log (Real.sqrt_pos.mpr ht),
    Real.sq_sqrt ht.le] using hh (-Real.log (Real.sqrt t))

theorem heat_magnitude_interval {α δ : ℝ} (hα : 0 < α) (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ρ : ℝ} (_hρ : 0 < ρ) {t : ℝ} (ht : 0 < t), α*ρ^2 ≤ t → 2*t ≤ 1 →
      ∀ {a : RealAxis.HeatSymbol} {d : Kinetic} (p : Medium a d (ρ^2) δ),
      (∀ x : UnitTorus, ‖physicalHeatVector ht x‖ ≤ C*ρ⁻¹^2) ∧
      (∀ x : UnitTorus, ‖p.state (physicalHeatVector ht x)‖ ≤ C*ρ⁻¹^2) ∧
      (∀ z, ‖physicalHeatSmoothedKernel ht p.effective z‖ ≤ C*ρ⁻¹^6) := by
  obtain ⟨B,hB,h⟩ := heat_domain
  let H := B*α⁻¹
  let G := 35*B*α⁻¹^2
  let F := 2*G+H
  let W := δ⁻¹*F
  let C := max H (max W ((W+H)*F))
  have hH : 0 ≤ H := by unfold H; positivity
  have hG : 0 ≤ G := by unfold G; positivity
  have hF : 0 ≤ F := by unfold F; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  refine ⟨C,hH.trans (le_max_left _ _),?_⟩
  intro ρ hρ t ht hαt hs a d p
  have ht' := inv_anti₀ (mul_pos hα (sq_pos_of_pos hρ)) hαt
  have hv (x : UnitTorus) : ‖physicalHeatVector ht x‖ ≤ H*ρ⁻¹^2 := by
    refine ((h ht hs x).1.trans (mul_le_mul_of_nonneg_left ht' hB)).trans_eq ?_
    simp only [H,mul_inv,inv_pow]
    ring
  have he (x : UnitTorus) : ‖diagonal a d (ρ^2) (physicalHeatDomain ht x)‖ ≤ F*ρ⁻¹^4 := by
    let u := physicalHeatDomain ht x
    have hu : ‖torusFreeGenerator 1 u‖ ≤ G*ρ⁻¹^4 := by
      refine ((h ht hs x).2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) ht' 2) (by positivity))).trans_eq ?_
      simp only [G,mul_inv,inv_pow]
      ring
    have hv' : ‖d.D u‖ ≤ 2*(G*ρ⁻¹^4) := by
      linarith only [hu,d.near u,norm_sub_norm_le (d.D u) (torusFreeGenerator 1 u),
        norm_nonneg (torusFreeGenerator 1 u)]
    have hc := ((Screen.corr a (ρ^2)).le_opNorm (physicalHeatVector ht x)).trans
      (mul_le_mul (corr_norm a (sq_pos_of_pos hρ)) (hv x) (norm_nonneg _) (by positivity))
    exact (norm_add_le _ _).trans ((add_le_add hv' hc).trans_eq (by unfold F; ring))
  have hw (x : UnitTorus) : ‖p.state (physicalHeatVector ht x)‖ ≤ W*ρ⁻¹^2 := by
    change ‖p.state (physicalHeatDomain ht x)‖ ≤ _
    rw [p.solve]
    refine (p.step.R.le_opNorm _).trans
      ((mul_le_mul (p.R_norm hd) (he x) (norm_nonneg _) (by positivity)).trans_eq ?_)
    unfold W
    field_simp
    ring
  refine ⟨fun x => (hv x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    fun x => (hw x).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)),?_⟩
  intro z
  change ‖⟪(physicalHeatDomain ht z.1:UnitTorusL2),
    p.effective (physicalHeatDomain ht z.2)⟫_ℂ‖ ≤ _
  rw [p.formula]
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul
    ((norm_sub_le _ _).trans (add_le_add (hw z.1) (hv z.1)))
    (he z.2) (norm_nonneg _) (by positivity)).trans ?_)
  refine le_trans (b := ((W+H)*F)*ρ⁻¹^6) (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))

theorem heat_magnitude {α δ : ℝ} (hα : 0 < α) (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ρ : ℝ} (hρ : 0 < ρ), 2*(α*ρ^2) ≤ 1 →
      ∀ {a : RealAxis.HeatSymbol} {d : Kinetic} (p : Medium a d (ρ^2) δ),
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      (∀ x : UnitTorus, ‖physicalHeatVector ht x‖ ≤ C*ρ⁻¹^2) ∧
      (∀ x : UnitTorus, ‖p.state (physicalHeatVector ht x)‖ ≤ C*ρ⁻¹^2) ∧
      (∀ z, ‖physicalHeatSmoothedKernel ht p.effective z‖ ≤ C*ρ⁻¹^6) := by
  obtain ⟨C,hC,h⟩ := heat_magnitude_interval hα hd
  refine ⟨C,hC,?_⟩
  intro ρ hρ hs a d p
  exact h hρ (mul_pos hα (sq_pos_of_pos hρ)) le_rfl hs p

end Critical.Shield.Alarm
