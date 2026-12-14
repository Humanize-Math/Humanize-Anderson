import FixedMass.PhysicalScreenedCumulantFar

/-! From far endpoints to one far slot or separated independent
regional groups. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem screeningScheduleInputReach_nonneg {n : ℕ} (q : Fin n → ScreeningRadius) :
    0 ≤ screeningScheduleInputReach q := Finset.sum_nonneg fun i _ ↦ (q i).inputReach_nonneg

set_option maxHeartbeats 1500000

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω}
  [IsProbabilityMeasure P] {n : ℕ}

theorem exists_scaledScreenedCumulant_le_far_endpoints {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε r d : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr : 0 < r),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      r ≤ d/(128*Real.pi) → ∀ (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius),
      8*(screeningScheduleInputReach q + ε*φ.radius) ≤ d →
      ∀ (marked : I → Bool) (a b : I → UnitTorus) (u v : I × Bool),
      ((Fintype.card I : ℝ)+2)*d ≤ dist (if u.2 then b u.1 else a u.1) (if v.2 then b v.1 else a v.1) →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      ‖uvOrderedCumulant μ (fun i ↦ scaledScreenedKernelSlot hm hr hα (marked i) U (a i) (b i))‖ ≤
        B*Real.exp (-γ*(d/r)) := by
  classical
  obtain ⟨A,γ₁,hA,hγ₁,hOne⟩ :=
    exists_scaledScreenedCumulant_le_of_one_far_slot (I := I) hm hδ hα
  obtain ⟨C,γ₂,hC,hγ₂,hSplit⟩ :=
    exists_scaledScreenedCumulant_le_separated_groups (P := P) (I := I) hm hδ hα
  let B₀ := max A C
  let γ := min (γ₁/(128*Real.pi)) (γ₂/4)
  have hB₀ : 0 ≤ B₀ := hA.trans (le_max_left _ _)
  have hP : 0 < 128 * Real.pi := by positivity
  refine ⟨B₀,γ,hB₀,lt_min (div_pos hγ₁ hP) (by positivity),?_⟩
  intro n φ W Bclamp ε r d hBclamp hε hr hr₁ hπr hTime hScale strength counterterm L q hPad
    marked a b u v hFar μ U hGap
  have hd : 0 < d := (div_pos_iff_of_pos_right hP).mp (hr.trans_le hScale)
  let R := d/4
  let M := R + screeningScheduleInputReach q
  have hM : 0 ≤ M := add_nonneg (by dsimp only [R]; positivity) (screeningScheduleInputReach_nonneg q)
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
    exact (hOne μ hr hr₁ hπr hTime U hGap marked a b i).trans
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
      have hLes : dist (a i) (a j) ≤ 3*d/8+3*d/8 :=
        hTri.trans (add_le_add ((Metric.mem_closedBall.mp hp).trans hM')
          ((Metric.mem_closedBall.mp hp').trans hM'))
      exact (not_le_of_gt (show 3*d/8+3*d/8 < d by linarith only [hd]))
        ((hSep i hi j hj).trans hLes)
    have h₂ := hSplit φ W hBclamp hε hr hr₁ hπr hTime (hScale.trans_eq hEqR.symm) hM
      strength counterterm L q (le_refl M) marked a b (fun i ↦ by
        rw [dist_comm,hEqR]; exact hNear i) S ⟨u.1,hu⟩ ⟨v.1,hv⟩ hDis hGap
    have hExp : Real.exp (-γ₂*(R/r)) ≤ Real.exp (-γ*(d/r)) := by
      apply Real.exp_le_exp.mpr
      rw [show -γ₂*(R/r) = -(γ₂/4)*(d/r) by dsimp only [R]; ring]
      exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (div_nonneg hd.le hr.le)
    exact h₂.trans (mul_le_mul (le_max_right _ _) hExp (Real.exp_pos _).le hB₀)

theorem exists_physicalScreenedCumulant_exponential_endpoint_distance {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε r : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr : 0 < r),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      ∀ (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius)
        (marked : I → Bool) (x : I × Bool → UnitTorus) (u v : I × Bool),
      let d := dist (x u) (x v)
      let k := (Fintype.card I : ℝ)+2
      128*Real.pi*r*k ≤ d →
      8*(screeningScheduleInputReach q + ε*φ.radius)*k ≤ d →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let V := fun i p ↦ if marked i then effectiveMarked K (U.operator p) else effectivePotential K (U.operator p)
      ‖physicalHeatCumulant μ (mul_pos hα (sq_pos_of_pos hr)) V x‖ ≤
        (B*Real.exp (-γ*(d/r))) / (∏ i, if marked i then r^4 else r^6) := by
  obtain ⟨B,γ,hB,hγ,hC⟩ :=
    exists_scaledScreenedCumulant_le_far_endpoints (P := P) (I := I) hm hδ hα
  let k := (Fintype.card I : ℝ)+2
  have hk : 0 < k := by dsimp only [k]; positivity
  refine ⟨B,γ/k,hB,div_pos hγ hk,?_⟩
  intro n φ W Bclamp ε r hBclamp hε hr hr₁ hπr hTime strength counterterm L q marked x u v d k' hScale hPad
    μ U hGap K V
  let R := d/k
  have hR : r ≤ R/(128*Real.pi) := by
    apply (le_div_iff₀ (by positivity : 0 < 128*Real.pi)).2
    apply (le_div_iff₀ hk).2
    simpa only [mul_comm r (128*Real.pi)] using hScale
  have hRPad : 8*(screeningScheduleInputReach q + ε*φ.radius) ≤ R :=
    (le_div_iff₀ hk).2 hPad
  have hDist : k*R ≤ dist (x u) (x v) := by
    dsimp only [R,d]
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ hk.ne']
  let a (i : I) := x (i,false)
  let b (i : I) := x (i,true)
  have hEnd (p : I × Bool) : (if p.2 then b p.1 else a p.1) = x p := by
    rcases p with ⟨i,s⟩
    cases s <;> rfl
  have h := hC φ W hBclamp hε hr hr₁ hπr hTime hR strength counterterm L q hRPad marked a b u v
    (by simpa only [hEnd] using hDist) hGap
  let s (i : I) : ℝ := if marked i then r^4 else r^6
  have hSlots : (fun i ↦ scaledScreenedKernelSlot hm hr hα (marked i) U (a i) (b i)) =
      fun i p ↦ (s i : ℂ) * physicalHeatSmoothedKernel (mul_pos hα (sq_pos_of_pos hr)) (V i p) (a i,b i) := by
    funext i p
    cases hi : marked i <;>
      simp [hi,s,scaledScreenedKernelSlot,scaledEffectiveKernelSlot,scaledMarkedKernelSlot,V,K]
  have hEq : uvOrderedCumulant μ (fun i ↦ scaledScreenedKernelSlot hm hr hα (marked i) U (a i) (b i)) =
      (↑(∏ i, s i) : ℂ) * physicalHeatCumulant μ (mul_pos hα (sq_pos_of_pos hr)) V x := by
    rw [hSlots, uvOrderedCumulant_mul_slots, ← Complex.ofReal_prod]
    rfl
  have hPos : 0 < ∏ i, s i := Finset.prod_pos fun i _ ↦ by
    dsimp only [s]
    split <;> positivity
  rw [hEq,norm_mul,Complex.norm_real,Real.norm_of_nonneg hPos.le,
    show -γ*(R/r) = -(γ/k)*(d/r) by dsimp only [R]; ring] at h
  exact (le_div_iff₀ hPos).2 (by simpa only [mul_comm] using h)

theorem exists_physicalRelativeScreenedCumulant_exponential_component {m δ α : ℝ} {ell : ℕ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (e : I × Bool ≃ Fin (ell+1)) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε r : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr : 0 < r),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      ∀ (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius)
        (marked : I → Bool) (x : Fin ell → UnitTorus) (i : Fin ell),
      let d := dist (0 : UnitTorus) (x i)
      let k := (Fintype.card I : ℝ)+2
      128*Real.pi*r*k ≤ d →
      8*(screeningScheduleInputReach q + ε*φ.radius)*k ≤ d →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let V := fun j p ↦ if marked j then effectiveMarked K (U.operator p) else effectivePotential K (U.operator p)
      ‖physicalRelativeCumulant μ (mul_pos hα (sq_pos_of_pos hr)) V e x‖ ≤
        (B*Real.exp (-γ*(d/r))) / (∏ j, if marked j then r^4 else r^6) := by
  obtain ⟨B,γ,hB,hγ,hC⟩ :=
    exists_physicalScreenedCumulant_exponential_endpoint_distance (P := P) (I := I) hm hδ hα
  refine ⟨B,γ,hB,hγ,?_⟩
  intro n φ W Bclamp ε r hBclamp hε hr hr₁ hπr hTime strength counterterm L q marked x i d k hScale hPad
    μ U hGap K V
  let y : I × Bool → UnitTorus := Fin.cons 0 x ∘ e
  have h₁ : y (e.symm 0) = 0 := by simp [y]
  have h₂ : y (e.symm i.succ) = x i := by simp [y]
  have h := hC φ W hBclamp hε hr hr₁ hπr hTime strength counterterm L q marked y (e.symm 0) (e.symm i.succ)
    (by simpa only [h₁,h₂] using hScale) (by simpa only [h₁,h₂] using hPad) hGap
  simpa only [physicalRelativeCumulant, h₁, h₂] using h

end FixedMass
