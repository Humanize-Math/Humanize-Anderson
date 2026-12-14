import FixedMass.RareBesselTalentiGain
import FixedMass.RareBesselLpExponents

/-! The two-space operator uses the Bessel gain derived from Talenti.
The exponent relation is exactly the Hölder relation in §7.4. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 650000
set_option maxRecDepth 3000

theorem exists_rareBesselOperator_Lp_of_Talenti
    (hSobolev : TalentiSharpSobolev4) {q : ℝ≥0∞}
    [Fact (1 ≤ q)] [Fact (1 ≤ rareBesselInputExponent q)]
    (hq₂ : 2 < q) (hq₄ : q ≤ 4) :
    ∃ (C : ℝ) (J : RareRealLp (rareBesselInputExponent q) →L[ℝ] RareRealLp q),
      0 ≤ C ∧ ‖J‖ ≤ C ∧ Monotone J ∧
      ∀ v : RareRealLp (rareBesselInputExponent q),
        (∀ᵐ x ∂(volume : Measure (Coordinates 4)), Integrable (fun y => rareBesselKernel (x-y)*v y)) ∧
        ⇑(J v) =ᵐ[(volume : Measure (Coordinates 4))] rareBesselConvolution v := by
  let r := q.toReal/2
  let p := rareBesselInputExponent q
  let s := p.toReal
  let b := 2*r/(r-1)
  have hqT : q < ⊤ := hq₄.trans_lt (by simp)
  have hq₀ : q ≠ 0 := (zero_lt_two.trans hq₂).ne'
  have hqr : (2 : ℝ) < q.toReal := by
    simpa only [ENNReal.toReal_ofNat] using
      (ENNReal.toReal_lt_toReal (by simp : (2 : ℝ≥0∞) ≠ ⊤) hqT.ne).2 hq₂
  have hqr' : q.toReal ≤ (4 : ℝ) := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_mono (by simp : (4 : ℝ≥0∞) ≠ ⊤) hq₄
  have hr : 1 < r := by dsimp [r]; linarith only [hqr]
  have hr₂ : r ≤ 2 := by dsimp [r]; linarith only [hqr']
  have hr₀ : r ≠ 0 := (zero_lt_one.trans hr).ne'
  obtain ⟨hp₁,hp₂⟩ := rareBesselInputExponent_bounds hq₂ hqT
  have hpT : p ≠ ⊤ := (hp₂.trans (by simp)).ne
  have hs : 1 < s := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤) hpT).2 hp₁
  have hInv : (2 : ℝ)⁻¹ + q.toReal⁻¹ = s⁻¹ := by
    have h := congrArg ENNReal.toReal (inv_rareBesselInputExponent q)
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr (by norm_num)) (ENNReal.inv_ne_top.mpr hq₀),
      ENNReal.toReal_inv,ENNReal.toReal_inv,ENNReal.toReal_inv,ENNReal.toReal_ofNat] at h
    exact h
  have hqrEq : q.toReal = 2*r := by dsimp [r]; ring
  have hConj : s.HolderConjugate b := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨hs,?_⟩
    rw [← hInv,hqrEq]
    dsimp only [b]
    field_simp [hr₀,sub_ne_zero.mpr hr.ne']
    ring
  have hExp : (r-1)*b = 2*r := by
    dsimp only [b]
    field_simp [sub_ne_zero.mpr hr.ne']
  have hQ : ENNReal.ofReal (2*r) = q := by rw [← hqrEq,ENNReal.ofReal_toReal hqT.ne]
  have hP : ENNReal.ofReal s = p := ENNReal.ofReal_toReal hpT
  have hGain (v : Coordinates 4 → ℝ) (hv : MemLp v p volume) :
      (∀ᵐ x ∂(volume : Measure (Coordinates 4)), Integrable (fun y => rareBesselKernel (x-y)*v y)) ∧
      MemLp (rareBesselConvolution v) q volume ∧
      eLpNorm (rareBesselConvolution v) q volume ≤ ENNReal.ofReal (rareBesselGainConstant r)*eLpNorm v p volume := by
    rw [← hP] at hv
    simpa only [hP,hQ] using rare_bessel_gain_of_Talenti hSobolev hr hr₂ hConj hExp hv
  obtain ⟨J,hJ,hMon,hAct⟩ := exists_rareBesselOperator_Lp_of_gain (rareBesselGainConstant_nonneg hr) hGain
  exact ⟨rareBesselGainConstant r,J,rareBesselGainConstant_nonneg hr,hJ,hMon,hAct⟩

end FixedMass
