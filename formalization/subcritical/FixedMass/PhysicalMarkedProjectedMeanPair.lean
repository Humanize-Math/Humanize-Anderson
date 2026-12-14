import FixedMass.StationaryPairMass
import FixedMass.ScreeningWeightedSchur

/-! Weighted control of the projected marked mean yields the required
bound for pairing the actual heat profile with two L² tests. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ComplexConjugate

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1800000 in
theorem norm_stationaryKernel_pair_le_of_anchor_mass (F : UnitTorus × UnitTorus → ℂ)
    (hF : Measurable F) {D : ℝ} (hD : ∀ z, ‖F z‖ ≤ D)
    (hS : ∀ a z, F (a+z.1,a+z.2) = F z) (u v : UnitTorusL2) :
    ‖∫ z : UnitTorus × UnitTorus, conj (v z.1)*F z*u z.2 ∂((volume : Measure UnitTorus).prod volume)‖ ≤
      (∫ y : UnitTorus,‖F (0,y)‖)*‖v‖*‖u‖ := by
  let Q (z : UnitTorus × UnitTorus) := ‖F z‖
  let X (z : UnitTorus × UnitTorus) : ℂ := (Q z:ℂ)
  have hX : Measurable X := Complex.continuous_ofReal.measurable.comp hF.norm
  have hXB (z : UnitTorus × UnitTorus) : ‖X z‖ ≤ D := by
    rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    exact hD z
  have hXS (a : UnitTorus) (z : UnitTorus × UnitTorus) : X (a+z.1,a+z.2) = X z := by
    dsimp only [X,Q]
    rw [hS]
  have hSection (a : UnitTorus) := stationaryKernel_pair_section_mass X hX hXB hXS a
  have hRow (x : UnitTorus) : (∫ y,Q (x,y)) ≤ ∫ y,Q (0,y) := by
    have h := (hSection x).2.trans (hSection 0).2.symm
    exact (by simpa only [X,integral_complex_ofReal,Complex.ofReal_re] using congrArg Complex.re h :
      (∫ y,Q (x,y)) = ∫ y,Q (0,y)).le
  have hCol (y : UnitTorus) : (∫ x,Q (x,y)) ≤ ∫ y,Q (0,y) := by
    have h := (hSection y).1.trans (hSection 0).2.symm
    exact (by simpa only [X,integral_complex_ofReal,Complex.ofReal_re] using congrArg Complex.re h :
      (∫ x,Q (x,y)) = ∫ y,Q (0,y)).le
  exact norm_integral_torusKernel_pair_le_of_schur hF hF.norm (integral_nonneg fun _ => norm_nonneg _)
    hD (fun _ => le_rfl) hRow hCol u v

set_option maxHeartbeats 1700000 in
theorem norm_markedProjectedMean_pair_le {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (F : UnitTorus × UnitTorus → ℂ) (hF : Continuous F) (hS : ∀ a z, F (a+z.1,a+z.2) = F z)
    (j : ℂ) (u v : UnitTorusL2) :
    let M (y : UnitTorus) := F (0,y)-(j*(compactTorusHeat4 1 (t+t) y:ℝ))
    let G (z : UnitTorus × UnitTorus) := F z-(j*(compactTorusHeat4 1 (t+t) (z.1-z.2):ℝ))
    ‖∫ z : UnitTorus × UnitTorus, conj (v z.1)*G z*u z.2 ∂((volume : Measure UnitTorus).prod volume)‖ ≤
      (∫ y : UnitTorus,uvScaledRelativeWeight r 8 y*‖M y‖)*‖v‖*‖u‖ := by
  intro M G
  have hT := uvCompactTorusHeat4_continuous (L := 1) (add_pos ht ht)
  have hG : Continuous G := hF.sub (continuous_const.mul (Complex.continuous_ofReal.comp
    (hT.comp (continuous_fst.sub continuous_snd))))
  obtain ⟨D,hD⟩ := (isCompact_range hG.norm).bddAbove
  have hGS (a : UnitTorus) (z : UnitTorus × UnitTorus) : G (a+z.1,a+z.2) = G z := by
    dsimp only [G]
    rw [hS,add_sub_add_left_eq_sub]
  have hEq (y : UnitTorus) : G (0,y) = M y := by dsimp only [G,M]; rw [zero_sub,compactTorusHeat4_even]
  have h := norm_stationaryKernel_pair_le_of_anchor_mass G hG.measurable (fun z => hD (mem_range_self z)) hGS u v
  simp_rw [hEq] at h
  have hMc : Continuous M := hF.comp (continuous_const.prodMk continuous_id) |>.sub
    (continuous_const.mul (Complex.continuous_ofReal.comp hT))
  have hI : Integrable (fun y => ‖M y‖) := hMc.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hWI : Integrable (fun y => uvScaledRelativeWeight r 8 y*‖M y‖) :=
    ((uvScaledRelativeWeight_continuous r 8 1).mul hMc.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hW := integral_mono hI hWI (fun y => le_mul_of_one_le_left (norm_nonneg _) (uvScaledRelativeWeight_one_le hr 8 y))
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW (norm_nonneg _)) (norm_nonneg _))

end FixedMass
