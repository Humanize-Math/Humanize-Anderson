import Critical.AlarmTransportDifference

/-! The dual of the heat operator maps the unit ball of L∞ into
functions Lipschitz at the heat radius. The proof uses the periodic
Gaussian second difference and a finite telescoping argument. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : (volume : Measure UnitTorus).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 => (volume : Measure (AddCircle (1:ℝ))))
    (fun _ => volume) (fun _ => Measure.measurePreserving_neg
      (volume : Measure (AddCircle (1:ℝ))))).map_eq
set_option maxHeartbeats 920000


theorem heat_cost {t : ℝ} (ht : 0 < t) (x : UnitTorus) :
    volumeCost (physicalHeatVector ht x) = 1 := by
  calc
    _ = ∫ y : UnitTorus, compactTorusHeat4 1 t (x-y) := by
      apply integral_congr_ae
      filter_upwards [eventuallyEq_physicalHeatVector ht x] with y hy
      rw [hy,torusHeatKernel,Complex.norm_real,Real.norm_of_nonneg]
      exact periodHeat4Real_nonneg _ _ _
    _ = _ := (integral_sub_left_eq_self (compactTorusHeat4 1 t)
      volume x).trans (compactTorusHeat4_mass 1 ht)

def unitHeat {t : ℝ} (ht : 0 < t) (w : UnitTorusL2) (x : UnitTorus) :=
  ⟪physicalHeatVector ht x,w⟫_ℂ

theorem unitHeat_bound {t : ℝ} (ht : 0 < t) {w : UnitTorusL2}
    (hw : ∀ᵐ z ∂(volume : Measure UnitTorus), ‖w z‖ ≤ 1) (x : UnitTorus) :
    ‖unitHeat ht w x‖ ≤ 1 := by
  rw [unitHeat,← inner_conj_symm,Complex.norm_conj]
  exact (volumeCost_pair hw _).trans_eq (heat_cost ht x)

theorem unitHeat_second {t : ℝ} (ht : 0 < t) {w : UnitTorusL2}
    (hw : ∀ᵐ z ∂(volume : Measure UnitTorus), ‖w z‖ ≤ 1) (x y : UnitTorus)
    (hy : ‖y‖/Real.sqrt t ≤ 1) :
    ‖unitHeat ht w (x-y) + unitHeat ht w (x+y) - 2*unitHeat ht w x‖ ≤
      960*(‖y‖/Real.sqrt t)^2 := by
  let P := physicalHeatVector (L := 1) ht
  let a := 960*(‖y‖/Real.sqrt t)^2
  let Z := P (x-y) + P (x+y) - (2:ℂ) • P x
  have he : unitHeat ht w (x-y) + unitHeat ht w (x+y) - 2*unitHeat ht w x = ⟪Z,w⟫_ℂ := by
    unfold Z
    rw [inner_sub_left,inner_add_left,inner_smul_left,map_ofNat]
    rfl
  rw [he,← inner_conj_symm,Complex.norm_conj]
  refine (volumeCost_pair hw Z).trans ?_
  have h₄ : 0 < 4*t := by positivity
  calc
    _ ≤ ∫ z : UnitTorus, a * ‖physicalHeatVector h₄ x z‖ := by
      refine integral_mono_ae ((Lp.memLp Z).integrable (by norm_num)).norm
        (((Lp.memLp _).integrable (by norm_num)).norm.const_mul _) ?_
      filter_upwards [Lp.coeFn_sub (P (x-y) + P (x+y)) ((2:ℂ) • P x),
        Lp.coeFn_add (P (x-y)) (P (x+y)),Lp.coeFn_smul (2:ℂ) (P x),
        eventuallyEq_physicalHeatVector ht (x-y),eventuallyEq_physicalHeatVector ht (x+y),
        eventuallyEq_physicalHeatVector ht x,eventuallyEq_physicalHeatVector h₄ x]
        with z h₁ h₂ h₃ h₄' h₅ h₆ h₇
      unfold Z
      rw [h₁,Pi.sub_apply,h₂,Pi.add_apply,h₃,Pi.smul_apply,smul_eq_mul]
      unfold P
      rw [h₄',h₅,h₆,h₇,torusHeatKernel,torusHeatKernel,torusHeatKernel,torusHeatKernel,
        ← Complex.ofReal_ofNat,← Complex.ofReal_mul,← Complex.ofReal_add,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_of_nonneg
          (show 0 ≤ compactTorusHeat4 1 (4*t) (x-z) from periodHeat4Real_nonneg _ _ _),
        show x-y-z = x-z-y by abel,show x+y-z = x-z+y by abel]
      exact second_difference ht _ _ hy
    _ = _ := by
      rw [integral_const_mul,← volumeCost,heat_cost,mul_one]

theorem unitHeat_lipschitz {t : ℝ} (ht : 0 < t) {w : UnitTorusL2}
    (hw : ∀ᵐ z ∂(volume : Measure UnitTorus), ‖w z‖ ≤ 1) (y : UnitTorus) :
    ‖unitHeat ht w y - unitHeat ht w 0‖ ≤ 3842*(‖y‖/Real.sqrt t) := by
  by_cases hz : y = 0
  · simp [hz]
  by_cases he : ‖y‖/Real.sqrt t ≤ 1
  · let f := fun i : ℕ => unitHeat ht w (i • y)
    have hd := div_pos (norm_pos_iff.mpr hz) (Real.sqrt_pos.mpr ht)
    have h : ‖f 1 - f 0‖ ≤ (2+4*960)*(‖y‖/Real.sqrt t) := by
      refine first_difference f (fun _ => unitHeat_bound ht hw _) (by norm_num) hd he ?_
      intro i
      have hh := unitHeat_second ht hw ((i+1) • y) y he
      rw [add_smul,one_smul,add_sub_cancel_right] at hh
      unfold f
      rw [show (i+2) • y = i • y + y + y by rw [succ_nsmul,succ_nsmul],
        add_smul,one_smul]
      convert hh using 2
      ring
    norm_num [f] at h
    exact h
  · refine (norm_sub_le _ _).trans ?_
    linarith only [unitHeat_bound ht hw y,unitHeat_bound ht hw 0,lt_of_not_ge he]

end Critical.Shield.Alarm.Mass
