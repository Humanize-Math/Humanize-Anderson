import FixedMass.PhysicalMixedCumulantFar

/-! The two clustering mechanisms cover all far configurations of the mixed heat slots. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω}
  [IsProbabilityMeasure P] {n : ℕ}

set_option maxHeartbeats 1500000 in
theorem exists_scaledPhysicalMixedCumulant_le_far_endpoints {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε r d : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr : 0 < r),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      r ≤ d/(128*Real.pi) → ∀ (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius),
      |coupling strength ε| ≤ 1 → 8*(screeningScheduleInputReach q + ε*φ.radius) ≤ d →
      ∀ (a b : I → UnitTorus) (isNoise : I → Bool) (u v : I × Bool),
      ((Fintype.card I : ℝ)+2)*d ≤ dist (if u.2 then b u.1 else a u.1) (if v.2 then b v.1 else a v.1) →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      ‖uvOrderedCumulant μ (fun i ↦ scaledPhysicalMixedHeatSlot φ W ε (coupling strength ε) hm hr hα U
        (isNoise i) (a i) (b i))‖ ≤ B * Real.exp (-γ*(d/r)) := by
  classical
  obtain ⟨A,γ₁,hA,hγ₁,hOne⟩ :=
    exists_scaledPhysicalMixedCumulant_le_of_one_far_slot (P := P) (I := I) hm hδ hα
  obtain ⟨C,γ₂,hC,hγ₂,hSplit⟩ :=
    exists_scaledPhysicalMixedCumulant_le_separated_groups (P := P) (I := I) hm hδ hα hα₁
  let B₀ := max A C
  let γ := min (γ₁/(128*Real.pi)) (γ₂/4)
  have hB₀ : 0 ≤ B₀ := hA.trans (le_max_left _ _)
  have hP : 0 < 128 * Real.pi := by positivity
  refine ⟨B₀,γ,hB₀,lt_min (div_pos hγ₁ hP) (by positivity),?_⟩
  intro n φ W Bclamp ε r d hBclamp hε hr hr₁ hπr hTime hScale strength counterterm L q hg hPad
    a b isNoise u v hFar μ U hGap
  have hd : 0 < d := (div_pos_iff_of_pos_right hP).mp (hr.trans_le hScale)
  let R := d/4
  let M := R + screeningScheduleInputReach q
  have hVal : 0 ≤ screeningScheduleInputReach q := Finset.sum_nonneg fun i _ ↦ (q i).inputReach_nonneg
  have hM : 0 ≤ M := add_nonneg (by dsimp only [R]; positivity) hVal
  have hEqR : R/(32*Real.pi) = d/(128*Real.pi) := by dsimp only [R]; ring
  by_cases h : ∃ i, d/(128*Real.pi) ≤ dist (a i) (b i)
  · obtain ⟨i,hi⟩ := h
    have hExp : Real.exp (-γ₁*(dist (a i) (b i)/r)) ≤ Real.exp (-γ*(d/r)) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ -γ₁*((d/(128*Real.pi))/r) :=
          mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right hi hr.le) (neg_nonpos.mpr hγ₁.le)
        _ = -(γ₁/(128*Real.pi))*(d/r) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (div_nonneg hd.le hr.le)
    exact (hOne φ W hε hr hr₁ hπr hTime hg L q U hGap a b isNoise i).trans
      (mul_le_mul (le_max_left _ _) hExp (Real.exp_pos _).le hB₀)
  · have hNear (i : I) : dist (a i) (b i) ≤ d/(128*Real.pi) :=
      (lt_of_not_ge fun h' ↦ h ⟨i,h'⟩).le
    let c (i : I × Bool) := if i.2 then b i.1 else a i.1
    have hAnchor (i : I × Bool) : dist (c i) (a i.1) ≤ d/2 := by
      rcases i with ⟨i,j⟩
      cases j
      · simp only [c,Bool.false_eq_true,if_false,dist_self]
        positivity
      · simp only [c,if_true,dist_comm (b i)]
        exact (hNear i).trans (div_le_div_of_nonneg_left hd.le (by norm_num)
          (by linarith only [Real.two_le_pi]))
    have hCentre : ((Fintype.card I : ℝ)+1)*d ≤ dist (a u.1) (a v.1) := by
      have h₁ := dist_triangle (c u) (a u.1) (c v)
      have h₂ := dist_triangle (a u.1) (a v.1) (c v)
      rw [dist_comm (a v.1) (c v)] at h₂
      change ((Fintype.card I : ℝ)+2)*d ≤ dist (c u) (c v) at hFar
      linarith only [hFar,h₁,h₂,hAnchor u,hAnchor v]
    obtain ⟨S,hu,hv,hSep⟩ := exists_finset_separated_split_of_far_pair a u.1 v.1 hd hCentre
    have hDis (i : I) (hi : i ∈ S) (j : I) (hj : j ∉ S) :
        Disjoint (Metric.closedBall (a i) (M+ε*φ.radius)) (Metric.closedBall (a j) (M+ε*φ.radius)) := by
      refine disjoint_left.mpr fun p hp hp' ↦ ?_
      have hTri := dist_triangle (a i) p (a j)
      rw [dist_comm (a i) p] at hTri
      have hM' : M+ε*φ.radius ≤ 3*d/8 := by dsimp only [M,R]; linarith only [hPad]
      have hI : dist p (a i) ≤ 3*d/8 := (Metric.mem_closedBall.mp hp).trans hM'
      have hJ : dist p (a j) ≤ 3*d/8 := (Metric.mem_closedBall.mp hp').trans hM'
      have hDist := (hSep i hi j hj).trans (hTri.trans (add_le_add hI hJ))
      linarith only [hDist,hd]
    have h₂ := hSplit φ W hBclamp hε hr hr₁ hπr hTime (hScale.trans_eq hEqR.symm) hM
      strength counterterm L q hg (le_refl M) a b isNoise (fun i ↦ by
        rw [dist_comm,hEqR]; exact hNear i) S ⟨u.1,hu⟩ ⟨v.1,hv⟩ hDis hGap
    have hExp : Real.exp (-γ₂*(R/r)) ≤ Real.exp (-γ*(d/r)) := by
      apply Real.exp_le_exp.mpr
      rw [show -γ₂*(R/r) = -(γ₂/4)*(d/r) by dsimp only [R]; ring]
      exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (div_nonneg hd.le hr.le)
    exact h₂.trans (mul_le_mul (le_max_right _ _) hExp (Real.exp_pos _).le hB₀)

theorem exists_scaledPhysicalMixedCumulant_exponential_endpoint_distance {m δ α Dreach : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα₁ : α ≤ 1) (hReach : 0 ≤ Dreach) (hCard : 0 < Fintype.card I) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε r : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr : 0 < r),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      ∀ (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius),
      |coupling strength ε| ≤ 1 → screeningScheduleInputReach q + ε*φ.radius ≤ Dreach*r →
      ∀ (a b : I → UnitTorus) (isNoise : I → Bool) (u v : I × Bool),
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      ‖uvOrderedCumulant μ (fun i ↦ scaledPhysicalMixedHeatSlot φ W ε (coupling strength ε) hm hr hα U
        (isNoise i) (a i) (b i))‖ ≤
        B * Real.exp (-γ*(dist (if u.2 then b u.1 else a u.1) (if v.2 then b v.1 else a v.1)/r)) := by
  obtain ⟨A,γ₁,hA,hγ₁,hOne⟩ := exists_scaledPhysicalMixedCumulant_le_of_one_far_slot (P := P) (I := I) hm hδ hα
  obtain ⟨B,γ₂,hB,hγ₂,hC⟩ := exists_scaledPhysicalMixedCumulant_le_far_endpoints (P := P) (I := I) hm hδ hα hα₁
  let k := (Fintype.card I : ℝ)+2
  have hk : 0 < k := by dsimp only [k]; positivity
  let γ := γ₂ / k
  have hγ : 0 < γ := div_pos hγ₂ hk
  let T := max (128*Real.pi) (8*Dreach) * k
  let D := max (A * Real.exp (γ*T)) B
  have hD : 0 ≤ D := hB.trans (le_max_right _ _)
  refine ⟨D,γ,hD,hγ,?_⟩
  intro n φ W Bclamp ε r hBclamp hε hr hr₁ hπr hTime strength counterterm L q hg hPad a b isNoise u v μ U hGap
  let d := dist (if u.2 then b u.1 else a u.1) (if v.2 then b v.1 else a v.1)
  by_cases hFar : T*r ≤ d
  · let R := d/k
    have hR : r ≤ R/(128*Real.pi) := by
      apply (le_div_iff₀ (by positivity : 0 < 128*Real.pi)).2
      apply (le_div_iff₀ hk).2
      calc
        _ = ((128*Real.pi) * k) * r := by ring
        _ ≤ T*r := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hk.le) hr.le
        _ ≤ d := hFar
    have hRPad : 8*(screeningScheduleInputReach q + ε*φ.radius) ≤ R := by
      apply (le_div_iff₀ hk).2
      calc
        _ ≤ (8*Dreach*r)*k := mul_le_mul_of_nonneg_right (by linarith only [hPad]) hk.le
        _ = ((8*Dreach)*k)*r := by ring
        _ ≤ T*r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hk.le) hr.le
        _ ≤ d := hFar
    have hDist : k*R ≤ d := by
      dsimp only [R]
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hk.ne']
    have h := hC φ W hBclamp hε hr hr₁ hπr hTime hR strength counterterm L q hg hRPad a b isNoise u v hDist hGap
    change _ ≤ D * Real.exp (-γ*(d/r))
    have hEq : -γ₂*(R/r) = -γ*(d/r) := by dsimp only [R,γ]; ring
    rw [hEq] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
  · let ⟨i⟩ := Fintype.card_pos_iff.mp hCard
    have h0 : ‖uvOrderedCumulant μ (fun i ↦ scaledPhysicalMixedHeatSlot φ W ε (coupling strength ε) hm hr hα U
        (isNoise i) (a i) (b i))‖ ≤ A :=
      (hOne φ W hε hr hr₁ hπr hTime hg L q U hGap a b isNoise i).trans
        (mul_le_of_le_one_right hA (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hγ₁.le) (div_nonneg dist_nonneg hr.le))))
    have hDnear : d/r ≤ T := (div_le_iff₀ hr).2 (le_of_not_ge hFar)
    have hExp : 1 ≤ Real.exp (γ*T) * Real.exp (-γ*(d/r)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left hDnear hγ.le]
    change _ ≤ D * Real.exp (-γ*(d/r))
    calc
      _ ≤ A := h0
      _ ≤ A * (Real.exp (γ*T) * Real.exp (-γ*(d/r))) := le_mul_of_one_le_right hA hExp
      _ = (A * Real.exp (γ*T)) * Real.exp (-γ*(d/r)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)

end FixedMass
