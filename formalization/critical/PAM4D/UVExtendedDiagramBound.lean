import PAM4D.ChainDiagram

/-!
# Rooted ultraviolet diagram bounds for extended positive kernels
-/

open Function MeasureTheory Finset
open scoped BigOperators ENNReal NNReal

noncomputable section
namespace PAM4D

private theorem ennreal_iSup_mul_of_monotone {f g : ℕ → ℝ≥0∞}
    (hf : Monotone f) (hg : Monotone g) :
    (⨆ a, f a) * (⨆ b, g b) = ⨆ n, f n * g n := by
  apply le_antisymm
  · rw [ENNReal.iSup_mul]
    refine iSup_le fun a ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun b ↦ ?_
    exact (mul_le_mul' (hf (le_max_left a b)) (hg (le_max_right a b))).trans
      (le_iSup (fun n ↦ f n * g n) (max a b))
  · refine iSup_le fun n ↦ ?_
    exact mul_le_mul' (le_iSup f n) (le_iSup g n)

private theorem ennreal_iSup_prod_trunc {ι : Type*} (s : Finset ι) (G : ι → ℝ≥0∞) :
    (∏ i ∈ s, G i) = ⨆ n : ℕ, ∏ i ∈ s, min (G i) (n : ℝ≥0∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    have hA : (⨆ n : ℕ, min (G a) (n : ℝ≥0∞)) = G a := by
      rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    calc
      _ = (⨆ n : ℕ, min (G a) (n : ℝ≥0∞)) *
          (⨆ n : ℕ, ∏ i ∈ s, min (G i) (n : ℝ≥0∞)) := congrArg₂ (· * ·) hA.symm ih
      _ = _ := ennreal_iSup_mul_of_monotone
        (fun a b hab ↦ min_le_min_left _ (Nat.cast_le.mpr hab))
        (fun a b hab ↦ Finset.prod_le_prod' fun i _ ↦ min_le_min_left _ (Nat.cast_le.mpr hab))

section FullDiagram

variable {V X : Type*} [Fintype V] [DecidableEq V]
  [PseudoMetricSpace X] [AddCommGroup X] [IsTopologicalAddGroup X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- The extended positive graph integral permits an infinite value of the
common pointwise majorant on a null set. All graph integrations retain the
complete weight and the prescribed anchored root. -/
def uvFullExtendedDiagramMass (μ : Measure X) (P : ℝ) (root : V)
    (mandatory covariance : Finset (V × V)) (kind : V × V → UVDiagramEdge)
    (J : UVDiagramEdge → X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∫⁻ y : {v : V // v ≠ root} → X,
    let z := uvAnchoredAssign root x y
    ENNReal.ofReal ((1 + uvLabeledDiameter root z) ^ P) *
      ((∏ e ∈ mandatory, J (kind e) (z e.1 - z e.2)) *
        (∏ e ∈ covariance, J .covariance (z e.1 - z e.2)))
      ∂Measure.pi (fun _ => μ)

private def uvExtendedTrunc (J : UVDiagramEdge → X → ℝ≥0∞) (n : ℕ)
    (k : UVDiagramEdge) (x : X) : ℂ := ((min (J k x) (n : ℝ≥0∞)).toReal : ℂ)

omit [PseudoMetricSpace X] [AddCommGroup X] [IsTopologicalAddGroup X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] in
private theorem uvExtendedTrunc_ofReal_norm (J : UVDiagramEdge → X → ℝ≥0∞) (n : ℕ)
    (k : UVDiagramEdge) (x : X) :
    ENNReal.ofReal ‖uvExtendedTrunc J n k x‖ = min (J k x) (n : ℝ≥0∞) := by
  rw [uvExtendedTrunc, Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top n)).ne]

set_option maxHeartbeats 850000 in
theorem uvFullExtendedDiagramMass_eq_iSup (μ : Measure X) (P : ℝ) (root : V)
    (mandatory covariance : Finset (V × V)) (kind : V × V → UVDiagramEdge)
    (J : UVDiagramEdge → X → ℝ≥0∞) (hJ : ∀ k, Measurable (J k)) (x : X) :
    uvFullExtendedDiagramMass μ P root mandatory covariance kind J x =
      ⨆ n : ℕ, uvFullDiagramMass μ P root mandatory covariance kind (uvExtendedTrunc J n) x := by
  let Y := {v : V // v ≠ root} → X
  let z (y : Y) := uvAnchoredAssign root x y
  let W (y : Y) := ENNReal.ofReal ((1 + uvLabeledDiameter root (z y)) ^ P)
  let A (e : V × V) (y : Y) := J (kind e) (z y e.1 - z y e.2)
  let B (e : V × V) (y : Y) := J .covariance (z y e.1 - z y e.2)
  let f (n : ℕ) (y : Y) := W y * ((∏ e ∈ mandatory, min (A e y) (n:ℝ≥0∞)) *
    (∏ e ∈ covariance, min (B e y) (n:ℝ≥0∞)))
  have hz (v : V) : Continuous (fun y ↦ z y v) := by
    by_cases h : v = root
    · simpa only [z,uvAnchoredAssign,dif_pos h] using (continuous_const : Continuous (fun _ : Y ↦ x))
    · simpa only [z,uvAnchoredAssign,dif_neg h] using (continuous_apply (⟨v,h⟩ : {v // v ≠ root}))
  have hDiameter : Continuous (fun y ↦ uvLabeledDiameter root (z y)) :=
    Continuous.finset_sup'_apply ⟨(root,root), mem_univ _⟩ (fun e _ ↦ (hz e.1).dist (hz e.2))
  have hW : Measurable W := ((measurable_const.add hDiameter.measurable).pow_const _).ennreal_ofReal
  have hf (n : ℕ) : Measurable (f n) := by
    refine hW.mul ((Finset.measurable_prod _ ?_).mul (Finset.measurable_prod _ ?_))
    · intro e _
      exact ((hJ (kind e)).comp ((hz e.1).sub (hz e.2)).measurable).min measurable_const
    · intro e _
      exact ((hJ .covariance).comp ((hz e.1).sub (hz e.2)).measurable).min measurable_const
  have hMono (a b : ℕ) (h : a ≤ b) (y : Y) : f a y ≤ f b y :=
    mul_le_mul_left' (mul_le_mul'
      (Finset.prod_le_prod' fun e _ ↦ min_le_min_left (A e y) (Nat.cast_le.mpr h))
      (Finset.prod_le_prod' fun e _ ↦ min_le_min_left (B e y) (Nat.cast_le.mpr h))) _
  have hPoint (y : Y) : W y * ((∏ e ∈ mandatory, A e y) * (∏ e ∈ covariance, B e y)) =
      ⨆ n, f n y := by
    rw [ennreal_iSup_prod_trunc mandatory, ennreal_iSup_prod_trunc covariance,
      ennreal_iSup_mul_of_monotone, ENNReal.mul_iSup]
    · intro a b h
      exact Finset.prod_le_prod' fun e _ ↦ min_le_min_left (A e y) (Nat.cast_le.mpr h)
    · intro a b h
      exact Finset.prod_le_prod' fun e _ ↦ min_le_min_left (B e y) (Nat.cast_le.mpr h)
  unfold uvFullExtendedDiagramMass
  change (∫⁻ y, W y * ((∏ e ∈ mandatory, A e y) * (∏ e ∈ covariance, B e y))
    ∂Measure.pi (fun _ ↦ μ)) = _
  simp_rw [hPoint]
  rw [lintegral_iSup hf hMono]
  congr 1
  funext n
  unfold uvFullDiagramMass
  apply lintegral_congr
  intro y
  have hD₀ : 0 ≤ uvLabeledDiameter root (z y) := by
    unfold uvLabeledDiameter
    exact (dist_nonneg : 0 ≤ dist (z y root) (z y root)).trans
      (Finset.le_sup' (fun e : V × V ↦ dist (z y e.1) (z y e.2)) (mem_univ (root,root)))
  have hW₀ : 0 ≤ (1 + uvLabeledDiameter root (z y)) ^ P :=
    Real.rpow_nonneg (by positivity) _
  change f n y = ENNReal.ofReal ((1 + uvLabeledDiameter root (z y)) ^ P *
    ‖(∏ e ∈ mandatory, uvExtendedTrunc J n (kind e) (z y e.1 - z y e.2)) *
      (∏ e ∈ covariance, uvExtendedTrunc J n .covariance (z y e.1 - z y e.2))‖)
  rw [ENNReal.ofReal_mul hW₀,norm_mul,ENNReal.ofReal_mul (norm_nonneg _),norm_prod,norm_prod,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ norm_nonneg _),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ norm_nonneg _)]
  simp only [f,W,A,B,uvExtendedTrunc_ofReal_norm]

theorem uvFullExtendedDiagramMass_le {I : Type*} [Fintype I] [DecidableEq I]
    (μ : Measure X) [SigmaFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {P : ℝ} (hP : 0 ≤ P)
    (slot : V → I) (root : V) (mandatory covariance : Finset (V × V))
    (kind : V × V → UVDiagramEdge) (J : UVDiagramEdge → X → ℝ≥0∞)
    (hEven : ∀ k x, J k (-x) = J k x) (hJ : ∀ k, Measurable (J k)) (C : ℝ≥0)
    (hDist : ∀ x y : X, dist x y = dist (x - y) 0)
    (hMass : ∀ k, (∫⁻ y, ENNReal.ofReal ((1 + dist y 0) ^ P) * J k y ∂μ) ≤ (C : ℝ≥0∞))
    (hSup : ∀ y, J .covariance y ≤ (C : ℝ≥0∞))
    (hMandatory : ∀ e ∈ mandatory, slot e.1 = slot e.2)
    (hFiber : ∀ a b, slot a = slot b → UVReach mandatory a b)
    (hCount : mandatory.card + Fintype.card I = Fintype.card V)
    (hConn : ∀ i, UVReach (covariance.image (uvSlotEdge slot)) (slot root) i) (x : X) :
    uvFullExtendedDiagramMass μ P root mandatory covariance kind J x ≤
      ((C ^ (mandatory.card + covariance.card) : ℝ≥0) : ℝ≥0∞) := by
  rw [uvFullExtendedDiagramMass_eq_iSup μ P root mandatory covariance kind J hJ x]
  refine iSup_le fun n ↦ ?_
  apply uvFullDiagramMass_le μ hP slot root mandatory covariance kind (uvExtendedTrunc J n)
    (fun k a ↦ by rw [uvExtendedTrunc, uvExtendedTrunc, hEven]) _ C hDist _ _
    hMandatory hFiber hCount hConn x
  · intro k
    exact Complex.continuous_ofReal.measurable.comp ((hJ k).min measurable_const).ennreal_toReal
  · intro k
    refine (lintegral_mono fun a ↦ mul_le_mul_left' ?_ _).trans (hMass k)
    rw [uvExtendedTrunc_ofReal_norm]
    exact min_le_left _ _
  · intro a
    apply (ENNReal.ofReal_le_ofReal_iff C.coe_nonneg).mp
    rw [ENNReal.ofReal_coe_nnreal,uvExtendedTrunc_ofReal_norm]
    exact (min_le_left _ _).trans (hSup a)

end FullDiagram

end PAM4D
