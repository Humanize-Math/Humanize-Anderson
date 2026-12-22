import PAM4D.PhysicalDiagram

/-!
# A single physical covariance majorant for finitely many insertion tests
-/

open Function MeasureTheory Finset Filter
open scoped BigOperators ENNReal NNReal Classical

noncomputable section

namespace PAM4D

private theorem uvRealCompactSupport_radius4 {f : Coordinates 4 → ℝ} (hf : HasCompactSupport f) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x, R < ‖x‖ → f x = 0 := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Coordinates 4)).mp hf.isBounded
  refine ⟨max R 0,le_max_right _ _,fun x hx => ?_⟩
  by_contra hn
  have h := hR (subset_closure hn : x ∈ tsupport f)
  rw [Metric.mem_closedBall,dist_zero_right] at h
  exact not_le_of_gt hx (h.trans (le_max_left _ _))

private theorem torusRealMollifier_abs_le_envelope4 {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
    (f a : Coordinates 4 → ℝ) (hc : HasCompactSupport a) (h : ∀ x, |f x| ≤ a x)
    (y : PAMTorus L) : |torusRealMollifier L f y| ≤ torusRealMollifier L a y := by
  obtain ⟨R,hR,ha⟩ := uvRealCompactSupport_radius4 hc
  have hf (x : Coordinates 4) (hx : R < ‖x‖) : f x = 0 :=
    abs_eq_zero.mp (le_antisymm ((h x).trans_eq (ha _ hx)) (abs_nonneg _))
  have hz : torusRepresentative4 L y ∈ periodCell L := by
    rw [periodCell_eq_pi (show 0 < L from Fact.out)]
    refine Set.mem_pi.mpr fun j _ => ?_
    simpa only [torusRepresentative4,zero_add] using (AddCircle.measurableEquivIco L 0 (y j)).2
  let t (j : Grid 4) := torusRepresentative4 L y + gridPoint L j
  have hEq (u : Coordinates 4 → ℝ) (hu : ∀ x, R < ‖x‖ → u x = 0) :
      torusRealMollifier L u y = ∑ j ∈ mollifierStencil 4 R, u (t j) := by
    unfold torusRealMollifier torusPeriodizedMollifier
    rw [mollifierPeriodize_eq_stencil hL hR (fun w => (u w : ℂ)) (fun w hw => by
      change (u w : ℂ) = 0
      rw [hu w hw,Complex.ofReal_zero]) hz]
    rw [← Complex.ofReal_sum,Complex.ofReal_re]
  rw [hEq f hf,hEq a ha]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => h (t k))

/-- Actual cross-covariance of two different real spatial tests, after
subtracting the common second endpoint. -/
def uvMixedCovariance4 (L : ℝ) [Fact (0 < L)] (f g : Coordinates 4 → ℝ) (z : PAMTorus L) : ℂ :=
  ((∫ y : PAMTorus L, torusRealMollifier L f (z-y)*torusRealMollifier L g (-y) : ℝ) : ℂ)

theorem uvMixedCovariance4_sub (L : ℝ) [Fact (0 < L)] (f g : Coordinates 4 → ℝ) (x z : PAMTorus L) :
    uvMixedCovariance4 L f g (x-z) =
      ((∫ y, torusRealMollifier L f (x-y)*torusRealMollifier L g (z-y) : ℝ) : ℂ) := by
  unfold uvMixedCovariance4
  congr 1
  conv_rhs => rw [← integral_add_right_eq_self (μ := (volume : Measure (PAMTorus L))) _ z]
  apply integral_congr_ae
  exact .of_forall fun y => by
    dsimp only
    rw [show x-(y+z) = x-z-y by abel,show z-(y+z) = -y by abel]

set_option maxHeartbeats 420000 in
theorem uvMixedCovariance4_norm_le (L : ℝ) [Fact (0 < L)] (hL : 1 ≤ L)
    (f g : Coordinates 4 → ℝ) {a : Coordinates 4 → ℝ} (ha : Continuous a) (hca : HasCompactSupport a)
    (hf : ∀ y, |f y| ≤ a y) (hg : ∀ y, |g y| ≤ a y) (x : PAMTorus L) :
    ‖uvMixedCovariance4 L f g x‖ ≤ ‖physicalUVCovariance4 L a x‖ := by
  let T := PAMTorus L
  let k : T → ℝ := torusRealMollifier L a
  obtain ⟨R,hR,haR⟩ := uvRealCompactSupport_radius4 hca
  obtain ⟨B,hB⟩ := hca.exists_bound_of_continuous ha
  have hkm : Measurable k := torusRealMollifier_measurable hL hR ha.measurable haR
  have hk₀ (y : T) : 0 ≤ k y := (abs_nonneg _).trans (torusRealMollifier_abs_le_envelope4 hL f a hca hf y)
  have hkB (y : T) : ‖k y‖ ≤ ((mollifierStencil 4 R).card:ℝ)*B := by
    rw [Real.norm_eq_abs]
    exact torusRealMollifier_abs_le hL hR haR (fun z => by simpa [Real.norm_eq_abs] using hB z) y
  let h (y : T) := k (x-y)*k (-y)
  have hh : Measurable h := (hkm.comp (measurable_const.sub measurable_id)).mul (hkm.comp measurable_neg)
  have hI : Integrable h := (integrable_const ((((mollifierStencil 4 R).card:ℝ)*B)^2)).mono'
    hh.aestronglyMeasurable (.of_forall fun y => by
      change ‖k (x-y)*k (-y)‖ ≤ _
      rw [norm_mul,pow_two]
      exact mul_le_mul (hkB _) (hkB _) (norm_nonneg _) ((norm_nonneg (k 0)).trans (hkB 0)))
  have hCov : physicalUVCovariance4 L a x = ((∫ y, h y : ℝ) : ℂ) := by
    conv_lhs => rw [← sub_zero x]
    rw [physicalUVCovariance4_eq_integral hL ha hca]
    simp only [zero_sub,h,k]
    rfl
  rw [hCov,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg (fun y => mul_nonneg (hk₀ _) (hk₀ _))),
    uvMixedCovariance4,Complex.norm_real]
  refine norm_integral_le_of_norm_le hI (.of_forall fun y => ?_)
  simp only [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul (torusRealMollifier_abs_le_envelope4 hL f a hca hf _)
    (torusRealMollifier_abs_le_envelope4 hL g a hca hg _) (abs_nonneg _) (hk₀ _)

/-- A finite family of test functions, including all derivatives of a
fixed order of a compactly supported smooth mollifier, admits one
nonnegative compactly supported test controlling every cross-covariance. -/
theorem uvMixedCovariance4_finite_envelope {I : Type*} [Fintype I] (f : I → Coordinates 4 → ℝ)
    (hf : ∀ i, Continuous (f i)) (hcf : ∀ i, HasCompactSupport (f i)) :
    ∃ a : Coordinates 4 → ℝ, Continuous a ∧ HasCompactSupport a ∧
      ∀ {L : ℝ} [Fact (0 < L)], 1 ≤ L → ∀ i j x, ‖uvMixedCovariance4 L (f i) (f j) x‖ ≤
        ‖physicalUVCovariance4 L a x‖ := by
  let a (x : Coordinates 4) := ∑ i, |f i x|
  have ha : Continuous a := continuous_finset_sum _ (fun i _ => (hf i).abs)
  have hca : HasCompactSupport a := by
    have h (s : Finset I) : HasCompactSupport (fun x => ∑ i ∈ s, |f i x|) := by
      induction s using Finset.induction_on with
      | empty => simpa only [sum_empty] using (HasCompactSupport.zero : HasCompactSupport (0 : Coordinates 4 → ℝ))
      | @insert i s hi hs =>
        simp only [sum_insert hi]
        exact (hcf i).abs.add hs
    exact h univ
  refine ⟨a,ha,hca,?_⟩
  intro L hL₀ hL i j x
  have h (i : I) (y : Coordinates 4) : |f i y| ≤ a y :=
    single_le_sum (f := fun i => |f i y|) (fun _ _ => abs_nonneg _) (mem_univ i)
  exact uvMixedCovariance4_norm_le L hL (f i) (f j) ha hca (h i) (h j) x

end PAM4D
