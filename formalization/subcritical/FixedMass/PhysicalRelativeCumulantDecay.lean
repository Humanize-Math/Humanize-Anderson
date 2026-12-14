import FixedMass.PhysicalScreenedCumulantFarGeometry
import FixedMass.CumulantCrudeGeometry

/-! Global exponential envelope of the actual relative cumulant.
At bounded diameter it follows from the uniform slot amplitudes.
Beyond the screening reach it uses independent regional approximations. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω}
  [IsProbabilityMeasure P] {n : ℕ}

theorem exists_physicalRelativeScreenedCumulant_global_decay
    {m δ α A : ℝ} {ell : ℕ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A)
    (e : I × Bool ≃ Fin (ell+1)) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε r : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr : 0 < r),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      ∀ (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius),
      screeningScheduleInputReach q + ε*φ.radius ≤ A*r →
      ∀ (marked : I → Bool) (x : Fin ell → UnitTorus),
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let V := fun j p ↦ if marked j then effectiveMarked K (U.operator p) else effectivePotential K (U.operator p)
      ‖physicalRelativeCumulant μ (mul_pos hα (sq_pos_of_pos hr)) V e x‖ ≤
        (B*Real.exp (-γ*(uvVertexDiameter (Fin.cons 0 x)/r))) / (∏ j, if marked j then r^4 else r^6) := by
  obtain ⟨B,γ,hB,hγ,hFar⟩ :=
    exists_physicalScreenedCumulant_exponential_endpoint_distance
      (P := P) (I := I) hm hδ hα
  obtain ⟨D,γ₀,hD,hγ₀,hDecay⟩ := exists_scaledScreenedKernelSlot_decay hm hδ hα
  let k := (Fintype.card I : ℝ)+2
  have hk : 0 < k := by dsimp only [k]; positivity
  let T := k*max (128*Real.pi) (8*A)
  let D₀ := cumulantWeightSum I * D^Fintype.card I
  have hD₀ : 0 ≤ D₀ := mul_nonneg (cumulantWeightSum_nonneg I) (pow_nonneg hD _)
  let C := max B (D₀ * Real.exp (γ*T))
  have hC : 0 ≤ C := hB.trans (le_max_left _ _)
  refine ⟨C,γ,hC,hγ,?_⟩
  intro n φ W Bclamp ε r hBclamp hε hr hr₁ hπr hTime strength counterterm L q hPad
    marked x μ U hGap K V
  let y (i : I × Bool) := Fin.cons (α := fun _ ↦ UnitTorus) 0 x (e i)
  let d := uvVertexDiameter (Fin.cons (α := fun _ ↦ UnitTorus) 0 x)
  let s (i : I) := if marked i then r^4 else r^6
  have hs : 0 < ∏ i, s i := Finset.prod_pos fun i _ ↦ by
    dsimp only [s]; split <;> positivity
  let ht := mul_pos hα (sq_pos_of_pos hr)
  have hNorm : 0 ≤ d/r := div_nonneg (uvVertexDiameter_nonneg _) hr.le
  change ‖physicalHeatCumulant μ ht V y‖ ≤ (C*Real.exp (-γ*(d/r))) / (∏ i, s i)
  by_cases hFarCase : T*r ≤ d
  · have h₁ : 128*Real.pi*r*k ≤ d := by
      refine le_trans ?_ hFarCase
      dsimp only [T]
      convert (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left (128*Real.pi) (8*A)) hk.le) hr.le) using 1 <;> ring
    have h₂ : 8*(screeningScheduleInputReach q + ε*φ.radius)*k ≤ d := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPad (by norm_num)) hk.le).trans ?_
      refine le_trans ?_ hFarCase
      dsimp only [T]
      convert (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right (128*Real.pi) (8*A)) hk.le) hr.le) using 1 <;> ring
    obtain ⟨p,_,hp⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty
      (fun p : Fin (ell+1) × Fin (ell+1) ↦
        dist (Fin.cons (α := fun _ ↦ UnitTorus) 0 x p.1) (Fin.cons (α := fun _ ↦ UnitTorus) 0 x p.2))
    have hDist : dist (y (e.symm p.1)) (y (e.symm p.2)) = d := by
      simpa only [y,e.apply_symm_apply,d,uvVertexDiameter] using hp.symm
    have h := hFar φ W hBclamp hε hr hr₁ hπr hTime strength counterterm L q marked y (e.symm p.1) (e.symm p.2)
      (by simpa only [hDist] using h₁) (by simpa only [hDist] using h₂) hGap
    rw [hDist] at h
    exact h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) hs.le)
  · let X (i : I) := scaledScreenedKernelSlot hm hr hα (marked i) U (y (i,false)) (y (i,true))
    have hX (i : I) : Measurable (X i) :=
      measurable_scaledScreenedKernelSlot hm hr hα (marked i) U (y (i,false)) (y (i,true))
    have hXLp (i : I) : eLpNorm (X i) (Fintype.card I) μ ≤ ENNReal.ofReal D := by
      have hB : ∀ᵐ p ∂μ, ‖X i p‖ ≤ D := by
        filter_upwards [hGap] with p hp
        refine (hDecay hr hr₁ hπr hTime (marked i) U p hp (y (i,false)) (y (i,true))).trans ?_
        exact mul_le_of_le_one_right hD (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ₀.le) (div_nonneg dist_nonneg hr.le)))
      simpa only [measure_univ,ENNReal.one_rpow,one_mul] using
        (eLpNorm_le_of_ae_bound (p := (Fintype.card I : ℝ≥0∞)) hB)
    have hCoarse := norm_uvOrderedCumulant_le_of_slotLpBounds X hX (fun _ ↦ D) (fun _ ↦ hD) hXLp
    rw [Finset.prod_const, Finset.card_univ] at hCoarse
    have hSlots : X = fun i p ↦ (s i : ℂ)*physicalHeatSmoothedKernel ht (V i p) (y (i,false),y (i,true)) := by
      funext i p
      cases hi : marked i <;>
        simp [X,hi,s,scaledScreenedKernelSlot,scaledMarkedKernelSlot,scaledEffectiveKernelSlot,V,K]
    have hEq : uvOrderedCumulant μ X =
        (↑(∏ i, s i) : ℂ)*physicalHeatCumulant μ ht V y := by
      rw [hSlots,uvOrderedCumulant_mul_slots,← Complex.ofReal_prod]
      rfl
    rw [hEq,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le] at hCoarse
    have hC₀ : D₀ ≤ C * Real.exp (-γ*(d/r)) := by
      have hd : d/r ≤ T := (div_le_iff₀ hr).2 (le_of_not_ge hFarCase)
      have hExp : 1 ≤ Real.exp (γ*T)*Real.exp (-γ*(d/r)) := by
        rw [← Real.exp_add,Real.one_le_exp_iff]
        linarith only [mul_le_mul_of_nonneg_left hd hγ.le]
      calc
        _ ≤ D₀*(Real.exp (γ*T)*Real.exp (-γ*(d/r))) := le_mul_of_one_le_right hD₀ hExp
        _ = (D₀*Real.exp (γ*T))*Real.exp (-γ*(d/r)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    exact (le_div_iff₀ hs).2 ((by simpa only [mul_comm] using hCoarse :
      ‖physicalHeatCumulant μ ht V y‖ * (∏ i, s i) ≤ D₀).trans hC₀)

end FixedMass
