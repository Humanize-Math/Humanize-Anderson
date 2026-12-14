import PAM4D.Scalar
import PAM4D.Localization
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Projection and common-noise comparison of the tagged covariance

The two children of a split are slots zero and one. The connector sees
the difference between the second endpoint of slot zero and the first
endpoint of slot one. Anchoring the first endpoint of the central slot
at zero leaves a single displacement in the raw third-cumulant profile.
-/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Interval NNReal Topology

noncomputable section

namespace PAM4D

section Placements

variable {X : Type*} [AddGroup X]

/-- The two placements in a raw third-cumulant profile. The Boolean chooses
the assignment of the two remaining slots to the ends of the central slot. -/
def thirdProfilePlacement (d : X) (central : Fin 3) (flip : Bool) : Fin 3 → X × X :=
  if central = 0 then
    if flip then ![(0, d), (d, d), (0, 0)] else ![(0, d), (0, 0), (d, d)]
  else if central = 1 then
    if flip then ![(d, d), (0, d), (0, 0)] else ![(0, 0), (0, d), (d, d)]
  else
    if flip then ![(d, d), (0, 0), (0, d)] else ![(0, 0), (d, d), (0, d)]

def thirdProfileConnector (H : X → ℝ) (d : X) (central : Fin 3) (flip : Bool) : ℝ :=
  H ((thirdProfilePlacement d central flip 0).2 -
    (thirdProfilePlacement d central flip 1).1)

theorem thirdProfile_connector_table (H : X → ℝ) (d : X) (heven : H (-d) = H d) :
    (thirdProfileConnector H d 0 false, thirdProfileConnector H d 0 true,
      thirdProfileConnector H d 1 false, thirdProfileConnector H d 1 true,
      thirdProfileConnector H d 2 false, thirdProfileConnector H d 2 true) =
    (H d, H 0, H 0, H d, H d, H d) := by
  simp [thirdProfileConnector, thirdProfilePlacement, heven]

variable [MeasurableSpace X] {ν : Measure X}

/-- The connector mass of the sum of the two profile placements, before
inserting its tagged covariance coefficient. -/
def thirdProfileMass (ν : Measure X) (K H : X → ℝ) (q : Fin 3) : ℝ :=
  ∫ d, K d * (thirdProfileConnector H d q false + thirdProfileConnector H d q true) ∂ν

/-- The possible contractions of the six raw profiles, integrated over their
single relative displacement. The two child slots see `I+J`, while the
unsplit slot sees `2I`. -/
theorem thirdProfile_mass_table {K H : X → ℝ} (heven : ∀ d, H (-d) = H d)
    (hK : Integrable K ν) (hKH : Integrable (fun d ↦ K d * H d) ν) :
    let I := ∫ d, K d * H d ∂ν
    let J := H 0 * ∫ d, K d ∂ν
    (thirdProfileMass ν K H 0, thirdProfileMass ν K H 1, thirdProfileMass ν K H 2) =
      (I + J, I + J, 2 * I) := by
  dsimp only
  have hK0 : Integrable (fun d ↦ K d * H 0) ν := hK.mul_const (H 0)
  have h0 : ∀ d, thirdProfileConnector H d 0 false = H d ∧
      thirdProfileConnector H d 0 true = H 0 ∧ thirdProfileConnector H d 1 false = H 0 ∧
      thirdProfileConnector H d 1 true = H d ∧ thirdProfileConnector H d 2 false = H d ∧
      thirdProfileConnector H d 2 true = H d := by
    intro d
    simpa only [Prod.mk.injEq] using thirdProfile_connector_table H d (heven d)
  simp only [thirdProfileMass, fun d ↦ (h0 d).1, fun d ↦ (h0 d).2.1, fun d ↦ (h0 d).2.2.1,
    fun d ↦ (h0 d).2.2.2.1, fun d ↦ (h0 d).2.2.2.2.1, fun d ↦ (h0 d).2.2.2.2.2,
    mul_add, integral_add hKH hK0, integral_add hK0 hKH, integral_add hKH hKH,
    integral_mul_const, Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

/-- The zero-mode contraction of the third profile when the two children
carry the same tag. The masses are evaluated from the actual placements. -/
theorem thirdProfile_split_mass {K H : X → ℝ} (heven : ∀ d, H (-d) = H d)
    (hK : Integrable K ν) (hKH : Integrable (fun d ↦ K d * H d) ν)
    {A : Type*} [Ring A] [Algebra ℝ A] (aa ab : A) :
    let I := ∫ d, K d * H d ∂ν
    let J := H 0 * ∫ d, K d ∂ν
    thirdProfileMass ν K H 0 • (aa * ab) + thirdProfileMass ν K H 1 • (aa * ab) +
      thirdProfileMass ν K H 2 • (ab * ab) =
    (2 * (I + J)) • (aa * ab) + (2 * I) • (ab * ab) := by
  have h := thirdProfile_mass_table heven hK hKH
  dsimp only at h ⊢
  rcases Prod.mk.inj h with ⟨h0, h⟩
  rcases Prod.mk.inj h with ⟨h1, h2⟩
  rw [h0, h1, h2, ← add_smul, two_mul, two_mul]

end Placements

section ProjectedDynamics

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Diagonal part of the upward third-cumulant contraction and the two
singleton contributions in a single split. -/
def projectedSplit (I J : ℝ) (aa ab a : A) : A :=
  (2 * (I + J)) • (aa * ab) + (2 * I) • (ab * ab) + (4 : ℝ) • (a * ab)

def localSplit (I₀ : ℝ) (aa ab : A) : A :=
  (2 * I₀) • (aa * ab + ab * ab)

/-- Subtracting the local mean removes four of the six diagonal
contributions to the mixed term `aa * ab`. -/
theorem projectedSplit_decomposition (I J I₀ : ℝ) (aa ab ζ : A) :
    projectedSplit I J aa ab (-(I₀ • aa) + ζ) =
      localSplit I₀ aa ab +
        ((2 * ((I - I₀) + (J - 2 * I₀))) • (aa * ab) +
          (2 * (I - I₀)) • (ab * ab) + (4 : ℝ) • (ζ * ab)) := by
  simp only [projectedSplit, localSplit, add_mul, neg_mul, smul_mul_assoc]
  module

/-- The principal contributions of the two splits give the matrix
vector field of the tagged ODE. -/
theorem localSplit_add_eq_taggedField (I₀ : ℝ) (b : Fin 2 → Fin 2 → A) (i j : Fin 2) :
    localSplit I₀ (b i i) (b i j) + localSplit I₀ (b j j) (b i j) =
      taggedField (2 * I₀) b i j := by
  simp only [localSplit, taggedField, add_mul]
  module

end ProjectedDynamics

section ProjectedError

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℂ A]

/-- Pointwise error of a split. The first term is the mean defect, the
second comes from replacing the heat constants, and the third from the
mass multiplier. The estimate uses the norm of the coefficients only. -/
theorem projectedSplit_error {I J I₀ ω w R : ℝ} {a aa ab ζ : A} {m : ℂ}
    (hζ : a = -(I₀ • aa) + ζ)
    (hI : |I - I₀| ≤ ω) (hJ : |J - 2 * I₀| ≤ ω)
    (hm : ‖m‖ ≤ 1) (hm₁ : ‖m - 1‖ ≤ w)
    (haa : ‖aa‖ ≤ R) (hab : ‖ab‖ ≤ R) :
    ‖m • projectedSplit I J aa ab a - localSplit I₀ aa ab‖ ≤
      4 * R * ‖ζ‖ + 6 * ω * R ^ 2 + 4 * |I₀| * w * R ^ 2 := by
  letI : NormedSpace ℝ A := (‹NormedAlgebra ℝ A›).toNormedSpace
  let D := (2 * ((I - I₀) + (J - 2 * I₀))) • (aa * ab) +
          (2 * (I - I₀)) • (ab * ab) + (4 : ℝ) • (ζ * ab)
  let P := localSplit I₀ aa ab
  have hR : 0 ≤ R := (norm_nonneg _).trans hab
  have hω : 0 ≤ ω := (abs_nonneg _).trans hI
  have hP₁ : ‖aa * ab‖ ≤ R ^ 2 := by
    rw [sq]
    exact (norm_mul_le _ _).trans (mul_le_mul haa hab (norm_nonneg _) hR)
  have hP₂ : ‖ab * ab‖ ≤ R ^ 2 := by
    rw [sq]
    exact (norm_mul_le _ _).trans (mul_le_mul hab hab (norm_nonneg _) hR)
  have hP : ‖P‖ ≤ 4 * |I₀| * R ^ 2 := by
    change ‖(2 * I₀) • (aa * ab + ab * ab)‖ ≤ _
    rw [norm_smul (2 * I₀ : ℝ) (aa * ab + ab * ab), Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hP₁ hP₂))
      (by positivity)).trans_eq (by ring)
  have hD₁ : ‖(2 * ((I - I₀) + (J - 2 * I₀))) • (aa * ab)‖ ≤ 4 * ω * R ^ 2 := by
    rw [norm_smul (2 * ((I - I₀) + (J - 2 * I₀)) : ℝ) (aa * ab),
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h := (abs_add_le (I - I₀) (J - 2 * I₀)).trans (add_le_add hI hJ)
    refine mul_le_mul ?_ hP₁ (norm_nonneg _) (by positivity)
    linarith
  have hD₂ : ‖(2 * (I - I₀)) • (ab * ab)‖ ≤ 2 * ω * R ^ 2 := by
    rw [norm_smul (2 * (I - I₀) : ℝ) (ab * ab), Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul (by linarith) hP₂ (norm_nonneg _) (by positivity)
  have hD₃ : ‖(4 : ℝ) • (ζ * ab)‖ ≤ 4 * (‖ζ‖ * R) := by
    rw [norm_smul (4 : ℝ) (ζ * ab), Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hab
      (norm_nonneg _))) (by norm_num)
  have hD : ‖D‖ ≤ 4 * R * ‖ζ‖ + 6 * ω * R ^ 2 := by
    calc
      ‖D‖ ≤ 4 * ω * R ^ 2 + 2 * ω * R ^ 2 + 4 * (‖ζ‖ * R) :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hD₁ hD₂)) hD₃)
      _ = _ := by ring
  have heq : m • projectedSplit I J aa ab a - P = m • D + (m - 1) • P := by
    rw [hζ, projectedSplit_decomposition]
    change m • (P + D) - P = _
    rw [sub_smul, one_smul, smul_add]
    abel
  change ‖m • projectedSplit I J aa ab a - P‖ ≤ _
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul m D, norm_smul (m - 1) P]
  have hw : 0 ≤ w := (norm_nonneg _).trans hm₁
  refine (add_le_add (mul_le_mul hm hD (norm_nonneg _) (by norm_num))
    (mul_le_mul hm₁ hP (norm_nonneg _) hw)).trans_eq ?_
  ring

/-- Scalar projection of both splits in the covariance equation, including
the contraction of the third-profile remainder. -/
def projectedTaggedCovariance (I J : ℝ) (mass : Fin 2 → ℂ) (a : Fin 2 → A)
    (b E : Fin 2 → Fin 2 → A) : Fin 2 → Fin 2 → A :=
  fun i j ↦ mass i • projectedSplit I J (b i i) (b i j) (a i) +
    mass j • projectedSplit I J (b j j) (b i j) (a j) + E i j

/-- In the max norm over the two tags, projection leaves just the covariance
remainder, the mean defect, the heat image error, and the mass error. -/
theorem projectedTaggedCovariance_error {I J I₀ ω w R Z Q : ℝ}
    {a ζ : Fin 2 → A} {b E : Fin 2 → Fin 2 → A} {mass : Fin 2 → ℂ}
    (hζ : ∀ i, a i = -(I₀ • b i i) + ζ i)
    (hI : |I - I₀| ≤ ω) (hJ : |J - 2 * I₀| ≤ ω)
    (hm : ∀ i, ‖mass i‖ ≤ 1) (hm₁ : ∀ i, ‖mass i - 1‖ ≤ w)
    (hb : ‖b‖ ≤ R) (hZ : ∀ i, ‖ζ i‖ ≤ Z) (hQ : ‖E‖ ≤ Q) :
    ‖projectedTaggedCovariance I J mass a b E - taggedField (2 * I₀) b‖ ≤
      Q + 8 * R * Z + 12 * ω * R ^ 2 + 8 * |I₀| * w * R ^ 2 := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hb
  have hω : 0 ≤ ω := (abs_nonneg _).trans hI
  have hw : 0 ≤ w := (norm_nonneg (mass 0 - 1)).trans (hm₁ 0)
  have hZ₀ : 0 ≤ Z := (norm_nonneg (ζ 0)).trans (hZ 0)
  have hQ₀ : 0 ≤ Q := (norm_nonneg _).trans hQ
  have hC : 0 ≤ Q + 8 * R * Z + 12 * ω * R ^ 2 + 8 * |I₀| * w * R ^ 2 := by positivity
  have hb' (i j : Fin 2) : ‖b i j‖ ≤ R :=
    (norm_le_pi_norm (b i) j).trans ((norm_le_pi_norm b i).trans hb)
  refine (pi_norm_le_iff_of_nonneg hC).mpr fun i ↦
    (pi_norm_le_iff_of_nonneg hC).mpr fun j ↦ ?_
  change ‖projectedTaggedCovariance I J mass a b E i j - taggedField (2 * I₀) b i j‖ ≤ _
  rw [← localSplit_add_eq_taggedField]
  let d (k : Fin 2) := mass k • projectedSplit I J (b k k) (b i j) (a k) -
    localSplit I₀ (b k k) (b i j)
  have hd (k : Fin 2) : ‖d k‖ ≤ 4 * R * Z + 6 * ω * R ^ 2 + 4 * |I₀| * w * R ^ 2 := by
    have h := projectedSplit_error (hζ k) hI hJ (hm k) (hm₁ k) (hb' k k) (hb' i j)
    exact h.trans (by
      gcongr
      exact hZ k)
  have heq : projectedTaggedCovariance I J mass a b E i j -
      (localSplit I₀ (b i i) (b i j) + localSplit I₀ (b j j) (b i j)) =
      d i + d j + E i j := by
    simp only [projectedTaggedCovariance, d]
    abel
  rw [heq]
  have hE := (norm_le_pi_norm (E i) j).trans ((norm_le_pi_norm E i).trans hQ)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (hd i) (hd j))) hE).trans_eq ?_)
  ring

/-- Integrating the projected equation assembles the three genuinely
different error sources before the scalar stability estimate is used. -/
theorem projectedCovariance_forcingBudget {I J ω w Z Q : ℝ → ℝ}
    {a ζ : ℝ → Fin 2 → A} {b E : ℝ → Fin 2 → Fin 2 → A} {mass : ℝ → Fin 2 → ℂ}
    {I₀ R T EQ EZ Eω Ew : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hζ : ∀ t ∈ Icc 0 T, ∀ i, a t i = -(I₀ • b t i i) + ζ t i)
    (hI : ∀ t ∈ Icc 0 T, |I t - I₀| ≤ ω t)
    (hJ : ∀ t ∈ Icc 0 T, |J t - 2 * I₀| ≤ ω t)
    (hm : ∀ t ∈ Icc 0 T, ∀ i, ‖mass t i‖ ≤ 1)
    (hm₁ : ∀ t ∈ Icc 0 T, ∀ i, ‖mass t i - 1‖ ≤ w t)
    (hb : ∀ t ∈ Icc 0 T, ‖b t‖ ≤ R)
    (hZ : ∀ t ∈ Icc 0 T, ∀ i, ‖ζ t i‖ ≤ Z t)
    (hQ : ∀ t ∈ Icc 0 T, ‖E t‖ ≤ Q t)
    (hi : IntervalIntegrable (fun t ↦
      ‖projectedTaggedCovariance (I t) (J t) (mass t) (a t) (b t) (E t) -
        taggedField (2 * I₀) (b t)‖) volume 0 T)
    (hQi : IntervalIntegrable Q volume 0 T) (hZi : IntervalIntegrable Z volume 0 T)
    (hωi : IntervalIntegrable ω volume 0 T) (hwi : IntervalIntegrable w volume 0 T)
    (hQb : (∫ t in (0 : ℝ)..T, Q t) ≤ EQ) (hZb : (∫ t in (0 : ℝ)..T, Z t) ≤ EZ)
    (hωb : (∫ t in (0 : ℝ)..T, ω t) ≤ Eω) (hwb : (∫ t in (0 : ℝ)..T, w t) ≤ Ew) :
    (∫ t in (0 : ℝ)..T,
      ‖projectedTaggedCovariance (I t) (J t) (mass t) (a t) (b t) (E t) -
        taggedField (2 * I₀) (b t)‖) ≤
      EQ + (8 * R) * EZ + (12 * R ^ 2) * Eω + (8 * |I₀| * R ^ 2) * Ew := by
  let ETotal (t : ℝ) :=
    Q t + (8 * R) * Z t + (12 * R ^ 2) * ω t + (8 * |I₀| * R ^ 2) * w t
  have hTotal : IntervalIntegrable ETotal volume 0 T :=
    ((hQi.add (hZi.const_mul _)).add (hωi.const_mul _)).add (hwi.const_mul _)
  have hInt : (∫ t in (0 : ℝ)..T, ETotal t) =
      (∫ t in (0 : ℝ)..T, Q t) + (8 * R) * (∫ t in (0 : ℝ)..T, Z t) +
        (12 * R ^ 2) * (∫ t in (0 : ℝ)..T, ω t) + (8 * |I₀| * R ^ 2) * (∫ t in (0 : ℝ)..T, w t) := by
    change (∫ t in (0 : ℝ)..T,
      Q t + (8 * R) * Z t + (12 * R ^ 2) * ω t + (8 * |I₀| * R ^ 2) * w t) = _
    rw [intervalIntegral.integral_add ((hQi.add (hZi.const_mul _)).add (hωi.const_mul _))
      (hwi.const_mul _), intervalIntegral.integral_add (hQi.add (hZi.const_mul _)) (hωi.const_mul _),
      intervalIntegral.integral_add hQi (hZi.const_mul _)]
    simp only [intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_mono_on hT hi hTotal (fun t ht ↦ ?_)).trans ?_
  · refine (projectedTaggedCovariance_error (hζ t ht) (hI t ht) (hJ t ht)
      (hm t ht) (hm₁ t ht) (hb t ht) (hZ t ht) (hQ t ht)).trans_eq ?_
    dsimp [ETotal]
    ring
  · rw [hInt]
    gcongr

end ProjectedError

section ScalarComparison

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Quantitative existence of the short-scale tagged flow. The radius is
twice the initial size and the time condition is independent of the dimension
of the coefficient algebra. -/
theorem taggedFlow_exists_short {c h T : ℝ} {a : Fin 2 → Fin 2 → A}
    (hh : 0 ≤ h) (hT : 0 ≤ T) (ha : ‖a‖ ≤ h)
    (hs : 8 * |c| * (2 * h) * (2 * h) * T ≤ h) :
    ∃ u : ℝ → Fin 2 → Fin 2 → A, u 0 = a ∧ Continuous u ∧
      (∀ t ∈ Icc 0 T, ‖u t‖ ≤ 2 * h) ∧
      (∀ t ∈ Ico 0 T, HasDerivWithinAt u (taggedField c (u t)) (Ici t) t) := by
  let R : ℝ≥0 := ⟨h, hh⟩
  let L : ℝ≥0 := ⟨8 * |c| * (2 * h), by positivity⟩
  let C : ℝ≥0 := ⟨8 * |c| * (2 * h) * (2 * h), by positivity⟩
  have hx (x : Fin 2 → Fin 2 → A) (hx : x ∈ Metric.closedBall a R) : ‖x‖ ≤ 2 * h := by
    change dist x a ≤ h at hx
    rw [dist_eq_norm] at hx
    have hbound := norm_add_le (x - a) a
    rw [sub_add_cancel] at hbound
    linarith
  have hzero : taggedField c (0 : Fin 2 → Fin 2 → A) = 0 := by ext i j; simp [taggedField]
  let pl : PicardLindelof (Fin 2 → Fin 2 → A) := {
    toFun := fun _ ↦ taggedField c
    tMin := 0
    tMax := T
    t₀ := ⟨0, le_rfl, hT⟩
    x₀ := a
    R := R
    L := L
    C := C
    isPicardLindelof := {
      ht₀ := ⟨le_rfl, hT⟩
      hR := hh
      lipschitz := fun _ _ ↦ lipschitzOnWith_iff_dist_le_mul.mpr (fun x hx' y hy' ↦ by
        simp only [dist_eq_norm]
        exact taggedField_sub_norm_le (hx x hx') (hx y hy'))
      cont := fun _ _ ↦ continuousOn_const
      norm_le := fun _ _ x hx' ↦ by
        have h' := taggedField_sub_norm_le (c := c) (hx x hx')
          (show ‖(0 : Fin 2 → Fin 2 → A)‖ ≤ 2 * h by simp [hh])
        rw [hzero, sub_zero, sub_zero] at h'
        exact h'.trans (mul_le_mul_of_nonneg_left (hx x hx') L.2)
      C_mul_le_R := by simpa [C, R, max_eq_left hT] using hs } }
  obtain ⟨f, hf⟩ := pl.exists_fixed
  refine ⟨f ∘ pl.proj, ?_, f.continuous.comp pl.continuous_proj, ?_, ?_⟩
  · have h0 := pl.proj_coe pl.t₀
    change pl.proj 0 = pl.t₀ at h0
    exact (congrArg f.toFun h0).trans f.map_t₀
  · intro t _
    exact hx _ (f.mem_closedBall (pl.proj t))
  · intro t ht
    have htc : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
    have hderiv : HasDerivWithinAt (f ∘ pl.proj) (taggedField c ((f ∘ pl.proj) t)) (Icc 0 T) t := by
      have hproj := pl.proj_coe (⟨t, htc⟩ : Icc pl.tMin pl.tMax)
      have h' := f.hasDerivWithinAt_next (⟨t, htc⟩ : Icc pl.tMin pl.tMax)
      simpa only [hf, hproj, Function.comp_apply] using h'
    exact hderiv.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-- Gronwall comparison for the projected tagged equation, with the
integrated forcing obtained by the fundamental theorem of calculus. -/
theorem taggedFlow_stability_integral {c R B δ T : ℝ}
    {b u E : ℝ → Fin 2 → Fin 2 → A}
    (hK : 0 < 8 * |c| * R) (hb : ContinuousOn b (Icc 0 T)) (hu : ContinuousOn u (Icc 0 T))
    (hE : Continuous E) (h₀ : ‖b 0 - u 0‖ ≤ δ)
    (hB : (∫ t in (0 : ℝ)..T, ‖E t‖) ≤ B)
    (hradius : ∀ t ∈ Ico 0 T, ‖b t‖ ≤ R ∧ ‖u t‖ ≤ R)
    (hderivB : ∀ t ∈ Ico 0 T, HasDerivWithinAt b (taggedField c (b t) + E t) (Ici t) t)
    (hderivU : ∀ t ∈ Ico 0 T, HasDerivWithinAt u (taggedField c (u t)) (Ici t) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖b t - u t‖ ≤ (δ + B) * Real.exp ((8 * |c| * R) * t) := by
  let e (s : ℝ) := ∫ v in (0 : ℝ)..s, E v
  letI : SecondCountableTopologyEither ℝ (Fin 2 → Fin 2 → A) := ⟨Or.inl inferInstance⟩
  have hde (s : ℝ) : HasDerivAt e (E s) s :=
    intervalIntegral.integral_hasDerivAt_right (hE.intervalIntegrable _ _)
      (hE.stronglyMeasurableAtFilter volume (𝓝 s)) hE.continuousAt
  have he : Continuous e := continuous_iff_continuousAt.mpr fun s ↦ (hde s).continuousAt
  have he0 : e 0 = 0 := intervalIntegral.integral_same
  have heB (s : ℝ) (hs : s ∈ Icc 0 T) : ‖e s‖ ≤ B := by
    refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
    exact (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hE.norm.intervalIntegrable _ _)).trans hB
  apply taggedFlow_stability hK hb hu he.continuousOn he0 h₀ heB hradius _ ht
  intro s hs
  convert (((hderivB s hs).sub (hderivU s hs)).sub (hde s).hasDerivWithinAt) using 1
  abel

/-- Uniform short-scale comparison when the primitive covariance forcing
has the budget obtained by integrating the projected equation. -/
theorem taggedFlow_short_rate {c R h Λ T κ entry forcing : ℝ}
    {b u E : ℝ → Fin 2 → Fin 2 → A}
    (hh : 0 < h) (hΛ : 1 ≤ Λ) (hκ : T * h ≤ κ)
    (hK : 0 < 8 * |c| * (R * h)) (hentry : 0 ≤ entry) (hforcing : 0 ≤ forcing)
    (hb : ContinuousOn b (Icc 0 T)) (hu : ContinuousOn u (Icc 0 T))
    (hE : Continuous E) (h₀ : ‖b 0 - u 0‖ ≤ entry * h ^ 2)
    (hB : (∫ t in (0 : ℝ)..T, ‖E t‖) ≤ forcing * (h ^ 2 * Λ + T * h ^ 3))
    (hradius : ∀ t ∈ Ico 0 T, ‖b t‖ ≤ R * h ∧ ‖u t‖ ≤ R * h)
    (hderivB : ∀ t ∈ Ico 0 T, HasDerivWithinAt b (taggedField c (b t) + E t) (Ici t) t)
    (hderivU : ∀ t ∈ Ico 0 T, HasDerivWithinAt u (taggedField c (u t)) (Ici t) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖b t - u t‖ ≤ (entry + forcing * (1 + κ)) *
      Real.exp ((8 * |c| * R) * κ) * (h ^ 2 * Λ) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hκ₀ : 0 ≤ κ := (mul_nonneg hT hh.le).trans hκ
  have hR : 0 < R := pos_of_mul_pos_left
    (show 0 < R * h from pos_of_mul_pos_right hK (by positivity)) hh.le
  have htime : h * t ≤ κ :=
    (mul_le_mul_of_nonneg_left ht.2 hh.le).trans (by simpa only [mul_comm] using hκ)
  have h_exp : Real.exp ((8 * |c| * (R * h)) * t) ≤ Real.exp ((8 * |c| * R) * κ) := by
    apply Real.exp_le_exp.mpr
    rw [show (8 * |c| * (R * h)) * t = (8 * |c| * R) * (h * t) by ring]
    exact mul_le_mul_of_nonneg_left htime (by positivity)
  have hterm : T * h ^ 3 ≤ κ * (h ^ 2 * Λ) := by
    have h₁ := mul_le_mul_of_nonneg_right hκ (sq_nonneg h)
    have h₂ := mul_le_mul_of_nonneg_left hΛ (mul_nonneg hκ₀ (sq_nonneg h))
    nlinarith
  have h_budget :
      entry * h ^ 2 + forcing * (h ^ 2 * Λ + T * h ^ 3) ≤
        (entry + forcing * (1 + κ)) * (h ^ 2 * Λ) := by
    have h₁ := mul_le_mul_of_nonneg_left hΛ (mul_nonneg hentry (sq_nonneg h))
    have h₂ := mul_le_mul_of_nonneg_left
      (add_le_add_left hterm (h ^ 2 * Λ)) hforcing
    nlinarith
  have h := taggedFlow_stability_integral hK hb hu hE h₀ hB hradius hderivB hderivU ht
  exact h.trans ((mul_le_mul h_budget h_exp (Real.exp_pos _).le (by positivity)).trans_eq (by ring))

/-- The principal matrix flow is the same in all four mixed-covariance
systems when their initial tags agree. -/
theorem taggedFlow_unique_in_ball {c R T : ℝ} {u₁ u₂ : ℝ → Fin 2 → Fin 2 → A}
    (hK : 0 < 8 * |c| * R) (hcont₁ : ContinuousOn u₁ (Icc 0 T))
    (hcont₂ : ContinuousOn u₂ (Icc 0 T)) (hinit : u₁ 0 = u₂ 0)
    (hball : ∀ t ∈ Ico 0 T, ‖u₁ t‖ ≤ R ∧ ‖u₂ t‖ ≤ R)
    (hderiv₁ : ∀ t ∈ Ico 0 T, HasDerivWithinAt u₁ (taggedField c (u₁ t)) (Ici t) t)
    (hderiv₂ : ∀ t ∈ Ico 0 T, HasDerivWithinAt u₂ (taggedField c (u₂ t)) (Ici t) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : u₁ t = u₂ t := by
  have h := taggedFlow_stability_integral (E := fun _ ↦ 0) hK hcont₁ hcont₂ continuous_const
    (δ := 0) (B := 0) (by simp [hinit]) (by simp) hball
    (fun s hs ↦ by simpa only [add_zero] using hderiv₁ s hs) hderiv₂ ht
  simp only [add_zero, zero_mul] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

end ScalarComparison

section MassCutoff

/-- The two bounds on the mass perturbation along the real heat path.
They remain valid for arbitrarily large imaginary parts. -/
theorem heatMass_perturbation {m : ℂ} {s : ℝ} (hm : 0 ≤ m.re) (hs : 0 ≤ s) :
    ‖Complex.exp (-m * (s : ℂ)) - 1‖ ≤ min 2 (‖m‖ * s) := by
  let F (t : ℝ) := Complex.exp (-m * (t : ℂ))
  have hnorm (t : ℝ) (ht : 0 ≤ t) : ‖F t‖ ≤ 1 := by
    change ‖Complex.exp (-m * (t : ℂ))‖ ≤ 1
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.mul_re]
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hm ht)
  have hF (t : ℝ) : HasDerivAt F (F t * -m) t := by
    simpa only [F, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-m)).cexp
  have h0 : F 0 = 1 := by simp [F]
  change ‖F s - 1‖ ≤ _
  rw [← h0]
  refine le_min ?_ ?_
  · have hh := norm_sub_le (F s) (F 0)
    have hf0 : ‖F 0‖ = 1 := by rw [h0, norm_one]
    linarith [hnorm s hs]
  · have hh := Convex.norm_image_sub_le_of_norm_deriv_le (C := ‖m‖)
      (fun t _ ↦ (hF t).differentiableAt)
      (fun t ht ↦ by
        rw [(hF t).deriv, norm_mul, norm_neg]
        exact mul_le_of_le_one_left (norm_nonneg _) (hnorm t ht))
      (convex_Ici (0 : ℝ)) (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr hs)
    simpa only [sub_zero, Real.norm_of_nonneg hs] using hh

/-- The truncated mass error in logarithmic time has a logarithmic
integrated bound, independent of the lower end of the heat path. -/
theorem heatMass_logIntegral {B ε T : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hRadius : ε ^ 2 * Real.exp (2 * T) ≤ 1) :
    (∫ t in (0 : ℝ)..T, min 2 (B * (ε ^ 2 * Real.exp (2 * t)))) ≤
      2 * Real.log (2 + B) := by
  let q (t : ℝ) := B * (ε ^ 2 * Real.exp (2 * t))
  let f (t : ℝ) := 2 * Real.log (1 + q t)
  let df (t : ℝ) := 4 * q t / (1 + q t)
  have hq (t : ℝ) : 0 ≤ q t := by dsimp [q]; positivity
  have hpos (t : ℝ) : 0 < 1 + q t := by linarith [hq t]
  have hq' (t : ℝ) : HasDerivAt q (2 * q t) t := by
    have h := ((((hasDerivAt_id t).const_mul 2).exp).const_mul (ε ^ 2)).const_mul B
    convert h using 1
    simp only [q, id_eq, mul_one]
    ring
  have hf' (t : ℝ) : HasDerivAt f (df t) t := by
    have h := (((hq' t).const_add 1).log (ne_of_gt (hpos t))).const_mul 2
    convert h using 1
    dsimp [df]
    ring
  have hq_cont : Continuous q := by dsimp [q]; fun_prop
  have hdf_cont : Continuous df :=
    (continuous_const.mul hq_cont).div (continuous_const.add hq_cont) (fun t ↦ (hpos t).ne')
  have hmin_cont : Continuous (fun t ↦ min 2 (q t)) := continuous_const.min hq_cont
  have hmono (t : ℝ) : min 2 (q t) ≤ df t := by
    change min 2 (q t) ≤ 4 * q t / (1 + q t)
    rw [le_div_iff₀ (hpos t)]
    by_cases h : q t ≤ 2
    · rw [min_eq_right h]
      nlinarith [mul_nonneg (hq t) (sub_nonneg.mpr h)]
    · rw [min_eq_left (le_of_not_ge h)]
      linarith
  have hf_int : (∫ t in (0 : ℝ)..T, df t) = f T - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hf' t)
      (hdf_cont.intervalIntegrable _ _)
  change (∫ t in (0 : ℝ)..T, min 2 (q t)) ≤ _
  calc
    _ ≤ ∫ t in (0 : ℝ)..T, df t := intervalIntegral.integral_mono_on hT
      (hmin_cont.intervalIntegrable _ _) (hdf_cont.intervalIntegrable _ _) (fun t _ ↦ hmono t)
    _ = _ := hf_int
    _ ≤ f T := by
      have h : 0 ≤ Real.log (1 + q 0) := Real.log_nonneg (by linarith [hq 0])
      dsimp [f]
      linarith
    _ ≤ _ := by
      have hqT : q T ≤ B := by
        dsimp [q]
        exact mul_le_of_le_one_right hB hRadius
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (hpos T) (by linarith)) (by norm_num)

end MassCutoff

section TimeConvolution

/-- The integrated tagged profile error costs the mass of the causal
transfer kernel once, uniformly in the length of the time interval. -/
theorem causal_lintegral_le (T : ℝ) {K F : ℝ → ℝ≥0∞}
    (hK : Measurable K) (hF : Measurable F) :
    (∫⁻ t in Icc (0 : ℝ) T, ∫⁻ v in Icc (0 : ℝ) t, K (t - v) * F v) ≤
      (∫⁻ u in Ici (0 : ℝ), K u) * (∫⁻ v in Icc (0 : ℝ) T, F v) := by
  let μ := volume.restrict (Icc (0 : ℝ) T)
  let G (t v : ℝ) := if v ≤ t then K (t - v) * F v else 0
  have hG : Measurable (fun p : ℝ × ℝ ↦ G p.1 p.2) := by
    change Measurable (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then K (p.1 - p.2) * F p.2 else 0)
    exact (Measurable.ite ((isClosed_le continuous_snd continuous_fst).measurableSet)
      ((hK.comp (measurable_fst.sub measurable_snd)).mul (hF.comp measurable_snd)) measurable_const)
  have hrect :
      (∫⁻ t in Icc (0 : ℝ) T, ∫⁻ v in Icc (0 : ℝ) t, K (t - v) * F v) =
        ∫⁻ t, ∫⁻ v, G t v ∂μ ∂μ := by
    apply setLIntegral_congr_fun measurableSet_Icc
    apply Eventually.of_forall
    intro t ht
    have hset : Iic t ∩ Icc 0 T = Icc 0 t := by
      ext v
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans ht.2⟩⟩
    change (∫⁻ v in Icc (0 : ℝ) t, K (t - v) * F v) = ∫⁻ v, G t v ∂μ
    have hfun : G t = (Iic t).indicator (fun v ↦ K (t - v) * F v) := by
      funext v
      by_cases hv : v ≤ t <;> simp [G, hv]
    rw [hfun, lintegral_indicator measurableSet_Iic]
    dsimp [μ]
    rw [Measure.restrict_restrict measurableSet_Iic, hset]
  rw [hrect, lintegral_lintegral_swap hG.aemeasurable]
  have hshift (v : ℝ) :
      (∫⁻ t in Ici v, K (t - v)) = ∫⁻ u in Ici (0 : ℝ), K u := by
    rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici]
    have hfun : (Ici v).indicator (fun t ↦ K (t - v)) =
        (fun t ↦ ((Ici (0 : ℝ)).indicator K) (t + -v)) := by
      funext t
      by_cases h : v ≤ t <;> simp [← sub_eq_add_neg, h, sub_nonneg]
    rw [hfun]
    exact lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
      ((Ici (0 : ℝ)).indicator K) (-v)
  calc
    (∫⁻ v, ∫⁻ t, G t v ∂μ ∂μ) ≤
        ∫⁻ v, (∫⁻ u in Ici (0 : ℝ), K u) * F v ∂μ := by
      apply lintegral_mono
      intro v
      calc
        (∫⁻ t, G t v ∂μ) ≤ ∫⁻ t, G t v := lintegral_mono' Measure.restrict_le_self le_rfl
        _ = (∫⁻ t in Ici v, K (t - v)) * F v := by
          have hfun : (fun t ↦ G t v) = (Ici v).indicator (fun t ↦ K (t - v) * F v) := by
            funext t
            by_cases h : v ≤ t <;> simp [G, h]
          rw [hfun, lintegral_indicator measurableSet_Ici]
          have hKt : Measurable (fun t : ℝ ↦ K (t - v)) :=
            hK.comp (measurable_id.sub measurable_const)
          exact lintegral_mul_const (F v) hKt
        _ = _ := by rw [hshift]
    _ = _ := lintegral_const_mul _ hF

end TimeConvolution

section FourierClock

/-- Radius where smoothing is removed at a fixed pair of Fourier
frequencies, after which only the flagged covariance equation is used. -/
def taggedFourierRadius (ε ρ Ω : ℝ) : ℝ :=
  min ρ (max ε Ω⁻¹)

theorem taggedFourierRadius_bounds {ε ρ Ω : ℝ}
    (hε : 0 < ε) (hερ : ε ≤ ρ) (hρ : ρ ≤ 1) (hΩ : 1 ≤ Ω) :
    0 < taggedFourierRadius ε ρ Ω ∧
      ρ / Ω ≤ taggedFourierRadius ε ρ Ω ∧
      ε ≤ taggedFourierRadius ε ρ Ω ∧
      taggedFourierRadius ε ρ Ω ≤ ρ := by
  have hΩ₀ : 0 < Ω := zero_lt_one.trans_le hΩ
  unfold taggedFourierRadius
  refine ⟨lt_min (hε.trans_le hερ) (hε.trans_le (le_max_left _ _)), le_min ?_ ?_,
    le_min hερ (le_max_left _ _), min_le_left _ _⟩
  · apply (div_le_iff₀ hΩ₀).mpr
    nlinarith [mul_nonneg (hε.trans_le hερ).le (sub_nonneg.mpr hΩ)]
  · apply le_max_of_le_right
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) hρ

/-- No volume-dependent Fourier loss is incurred when removing the
Gaussian smoothing at the intermediate radius. -/
theorem taggedFourierRadius_low_frequency {ε ρ Ω : ℝ} (hΩ : 0 < Ω)
    (hεΩ : Ω ≤ ε⁻¹) (hε : 0 < ε) :
    taggedFourierRadius ε ρ Ω * Ω ≤ 1 := by
  have h₁ : ε ≤ Ω⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hΩ).mpr
    have h := mul_le_mul_of_nonneg_right hεΩ hε.le
    rw [inv_mul_cancel₀ hε.ne'] at h
    simpa only [mul_comm] using h
  rw [taggedFourierRadius, max_eq_right h₁]
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hΩ.le).trans_eq (inv_mul_cancel₀ hΩ.ne')

/-- The high-frequency clock cost and the transferred initial remainder. -/
theorem taggedFourierRadius_clock {ε ρ Ω : ℝ}
    (hε : 0 < ε) (hερ : ε ≤ ρ) (hρ : ρ ≤ 1) (hΩ : 1 ≤ Ω) :
    let r := taggedFourierRadius ε ρ Ω
    Real.log (ρ / ε) - Real.log (r / ε) ≤ Real.log Ω ∧
      (ε / r) ^ 2 ≤ ρ⁻¹ ^ 2 * ε ^ 2 * Ω ^ 2 := by
  obtain ⟨hr, hLower, hεr, _⟩ := taggedFourierRadius_bounds hε hερ hρ hΩ
  dsimp only
  have hρ₀ : 0 < ρ := hε.trans_le hερ
  have hΩ₀ : 0 < Ω := zero_lt_one.trans_le hΩ
  have hRatio : ρ / taggedFourierRadius ε ρ Ω ≤ Ω := by
    apply (div_le_iff₀ hr).mpr
    have h := (div_le_iff₀ hΩ₀).mp hLower
    simpa only [mul_comm] using h
  constructor
  · rw [← Real.log_div (div_ne_zero hρ₀.ne' hε.ne') (div_ne_zero hr.ne' hε.ne')]
    have hh : (ρ / ε) / (taggedFourierRadius ε ρ Ω / ε) = ρ / taggedFourierRadius ε ρ Ω := by
      field_simp [hε.ne', hr.ne']
    rw [hh]
    exact Real.log_le_log (div_pos hρ₀ hr) hRatio
  · have hinv : ε / taggedFourierRadius ε ρ Ω ≤ ε * Ω / ρ := (div_le_div_iff₀ hr hρ₀).mpr (by
      have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mp hRatio) hε.le
      linarith only [h, show ε * (Ω * taggedFourierRadius ε ρ Ω) =
        ε * Ω * taggedFourierRadius ε ρ Ω by ring])
    have h := pow_le_pow_left₀ (div_nonneg hε.le hr.le) hinv 2
    convert h using 1
    ring

/-- Removing the four exterior heat factors at the selected radius costs
at most `exp (2δ)` in the low-frequency range. -/
theorem taggedFourier_unsmoothing_bound {δ ε ρ Ω q : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 < ε) (hερ : ε ≤ ρ) (hΩ : 0 < Ω) (hεΩ : Ω ≤ ε⁻¹)
    (hq : q ≤ Ω ^ 2) :
    Real.exp (2 * δ * taggedFourierRadius ε ρ Ω ^ 2 * q) ≤ Real.exp (2 * δ) := by
  have hr := taggedFourierRadius_low_frequency (ρ := ρ) hΩ hεΩ hε
  have hr₀ : 0 ≤ taggedFourierRadius ε ρ Ω :=
    le_min (hε.le.trans hερ) (hε.le.trans (le_max_left _ _))
  have hsq := pow_le_pow_left₀ (mul_nonneg hr₀ hΩ.le) hr 2
  rw [mul_pow, one_pow] at hsq
  apply Real.exp_le_exp.mpr
  have h := (mul_le_mul_of_nonneg_left hq (sq_nonneg (taggedFourierRadius ε ρ Ω))).trans hsq
  calc
    _ = (2 * δ) * (taggedFourierRadius ε ρ Ω ^ 2 * q) := by ring
    _ ≤ (2 * δ) * 1 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := mul_one _

private theorem complexFourier_drift {a b K : ℝ} {F D : ℝ → ℂ}
    (hab : a ≤ b) (hcont : ContinuousOn F (Icc a b))
    (hderiv : ∀ t ∈ Ico a b, HasDerivWithinAt F (D t) (Icc a b) t)
    (hbound : ∀ t ∈ Ico a b, ‖D t‖ ≤ K) :
    ‖F b - F a‖ ≤ K * (b - a) :=
  norm_image_sub_le_of_norm_deriv_right_le_segment (f' := D) hcont
    (fun t ht ↦ (hderiv t ht).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    hbound b ⟨hab, le_rfl⟩

/-- Continue the intermediate-smoothing estimate to the end of the heat
path. The derivative is the *raw*, fully flagged covariance derivative. -/
theorem taggedFourier_terminal_error {ε ρ Ω h L C tail : ℝ} {F D : ℝ → ℂ} {lead : ℂ}
    (hε : 0 < ε) (hερ : ε ≤ ρ) (hρ : ρ ≤ 1) (hΩ : 1 ≤ Ω)
    (hh : 0 ≤ h) (hC : 0 ≤ C) (htail : 0 ≤ tail)
    (hint : ‖F (Real.log (taggedFourierRadius ε ρ Ω / ε)) - lead‖ ≤
      C * L ^ 4 * (h ^ 2 + h * (ε / taggedFourierRadius ε ρ Ω) ^ 2))
    (hcont : ContinuousOn F
      (Icc (Real.log (taggedFourierRadius ε ρ Ω / ε)) (Real.log (ρ / ε) + tail)))
    (hderiv : ∀ t ∈ Ico (Real.log (taggedFourierRadius ε ρ Ω / ε)) (Real.log (ρ / ε) + tail),
      HasDerivWithinAt F (D t) (Icc (Real.log (taggedFourierRadius ε ρ Ω / ε))
        (Real.log (ρ / ε) + tail)) t)
    (hD : ∀ t ∈ Ico (Real.log (taggedFourierRadius ε ρ Ω / ε)) (Real.log (ρ / ε) + tail),
      ‖D t‖ ≤ C * L ^ 4 * h ^ 2) :
    ‖F (Real.log (ρ / ε) + tail) - lead‖ ≤
      (C * (1 + tail + ρ⁻¹ ^ 2)) * L ^ 4 *
        (h ^ 2 * (1 + Real.log Ω) + h * ε ^ 2 * Ω ^ 2) := by
  let r := taggedFourierRadius ε ρ Ω
  let t₀ := Real.log (r / ε)
  let T := Real.log (ρ / ε) + tail
  obtain ⟨hr, _, _, hrρ⟩ := taggedFourierRadius_bounds hε hερ hρ hΩ
  obtain ⟨htime, herror⟩ := taggedFourierRadius_clock hε hερ hρ hΩ
  have hsmall : t₀ ≤ Real.log (ρ / ε) :=
    Real.log_le_log (div_pos hr hε) (div_le_div_of_nonneg_right hrρ hε.le)
  have ht₀ : t₀ ≤ T := hsmall.trans (le_add_of_nonneg_right htail)
  have htime' : T - t₀ ≤ Real.log Ω + tail := by dsimp [T, t₀, r]; linarith
  have hdrift : ‖F T - F t₀‖ ≤ C * L ^ 4 * h ^ 2 * (Real.log Ω + tail) :=
    (complexFourier_drift ht₀ hcont hderiv hD).trans
      (mul_le_mul_of_nonneg_left htime' (by positivity))
  have hres : h * (ε / r) ^ 2 ≤ h * (ρ⁻¹ ^ 2 * ε ^ 2 * Ω ^ 2) :=
    mul_le_mul_of_nonneg_left herror hh
  have hlog := Real.log_nonneg hΩ
  have htimeProd : 1 + Real.log Ω + tail ≤ (1 + tail) * (1 + Real.log Ω) := by
    nlinarith [mul_nonneg htail hlog]
  have htotal :
      h ^ 2 * (Real.log Ω + tail) + (h ^ 2 + h * (ε / r) ^ 2) ≤
        (1 + tail + ρ⁻¹ ^ 2) * (h ^ 2 * (1 + Real.log Ω) + h * ε ^ 2 * Ω ^ 2) := by
    have h₁ := mul_le_mul_of_nonneg_left htimeProd (sq_nonneg h)
    have h₂ : h * (ρ⁻¹ ^ 2 * ε ^ 2 * Ω ^ 2) ≤
        (1 + tail + ρ⁻¹ ^ 2) * (h * ε ^ 2 * Ω ^ 2) := by
      have h := mul_le_mul_of_nonneg_right
        (show ρ⁻¹ ^ 2 ≤ 1 + tail + ρ⁻¹ ^ 2 by linarith) (by positivity : 0 ≤ h * ε ^ 2 * Ω ^ 2)
      convert h using 1
      ring
    have h₃ := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (sq_nonneg ρ⁻¹) : 1 + tail ≤ 1 + tail + ρ⁻¹ ^ 2)
        (by positivity : 0 ≤ h ^ 2 * (1 + Real.log Ω))
    calc
      _ = h ^ 2 * (1 + Real.log Ω + tail) + h * (ε / r) ^ 2 := by ring
      _ ≤ h ^ 2 * ((1 + tail) * (1 + Real.log Ω)) + h * (ρ⁻¹ ^ 2 * ε ^ 2 * Ω ^ 2) :=
        add_le_add h₁ hres
      _ = (1 + tail) * (h ^ 2 * (1 + Real.log Ω)) + h * (ρ⁻¹ ^ 2 * ε ^ 2 * Ω ^ 2) := by ring
      _ ≤ (1 + tail + ρ⁻¹ ^ 2) * (h ^ 2 * (1 + Real.log Ω)) +
          (1 + tail + ρ⁻¹ ^ 2) * (h * ε ^ 2 * Ω ^ 2) := add_le_add h₃ h₂
      _ = _ := by ring
  have htri := norm_sub_le_norm_sub_add_norm_sub (F T) (F t₀) lead
  change ‖F T - lead‖ ≤ _
  refine htri.trans ((add_le_add hdrift hint).trans ?_)
  change C * L ^ 4 * h ^ 2 * (Real.log Ω + tail) + C * L ^ 4 * (h ^ 2 + h * (ε / r) ^ 2) ≤ _
  calc
    _ = C * L ^ 4 * (h ^ 2 * (Real.log Ω + tail) + (h ^ 2 + h * (ε / r) ^ 2)) := by ring
    _ ≤ C * L ^ 4 * ((1 + tail + ρ⁻¹ ^ 2) * (h ^ 2 * (1 + Real.log Ω) + h * ε ^ 2 * Ω ^ 2)) :=
      mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = _ := by ring

end FourierClock

section CommonNoise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The centered mixed covariance of two observations on the common noise.
Complex conjugation includes the sign change of the second Fourier input
when the observations come from conjugate kernels. -/
def mixedCovariance (μ : Measure Ω) (U V : Ω → ℂ) : ℂ :=
  ∫ ω, U ω * star (V ω) ∂μ

/-- The four-term polarization of the mixed covariance is the actual
second moment of the difference, with no independence assumption. -/
theorem mixedCovariance_difference {X Y : Ω → ℂ}
    (hXX : Integrable (fun ω ↦ X ω * star (X ω)) μ)
    (hXY : Integrable (fun ω ↦ X ω * star (Y ω)) μ)
    (hYX : Integrable (fun ω ↦ Y ω * star (X ω)) μ)
    (hYY : Integrable (fun ω ↦ Y ω * star (Y ω)) μ) :
    mixedCovariance μ X X - mixedCovariance μ X Y -
      mixedCovariance μ Y X + mixedCovariance μ Y Y =
      ((∫ ω, ‖X ω - Y ω‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  unfold mixedCovariance
  have hdiff : Integrable (fun ω ↦ X ω * star (X ω) - X ω * star (Y ω)) μ := hXX.sub hXY
  have hdiff' : Integrable (fun ω ↦ X ω * star (X ω) - X ω * star (Y ω) - Y ω * star (X ω)) μ :=
    hdiff.sub hYX
  rw [← integral_sub hXX hXY, ← integral_sub hdiff hYX, ← integral_add hdiff' hYY]
  rw [← integral_complex_ofReal]
  congr 1
  funext ω
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  change X ω * star (X ω) - X ω * star (Y ω) - Y ω * star (X ω) +
    Y ω * star (Y ω) = (X ω - Y ω) * star (X ω - Y ω)
  rw [star_sub]
  ring

/-- All four systems are compared with the same tagged coefficient, so the
mass-independent leading profile cancels before taking the real variance. -/
theorem commonNoise_energy_bound {X Y : Ω → ℂ} {lead : ℂ} {err : ℝ}
    (hXX : Integrable (fun ω ↦ X ω * star (X ω)) μ)
    (hXY : Integrable (fun ω ↦ X ω * star (Y ω)) μ)
    (hYX : Integrable (fun ω ↦ Y ω * star (X ω)) μ)
    (hYY : Integrable (fun ω ↦ Y ω * star (Y ω)) μ)
    (h1 : ‖mixedCovariance μ X X - lead‖ ≤ err)
    (h2 : ‖mixedCovariance μ X Y - lead‖ ≤ err)
    (h3 : ‖mixedCovariance μ Y X - lead‖ ≤ err)
    (h4 : ‖mixedCovariance μ Y Y - lead‖ ≤ err) :
    (∫ ω, ‖X ω - Y ω‖ ^ 2 ∂μ) ≤ 4 * err := by
  have hreal : 0 ≤ ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [← Real.norm_of_nonneg hreal, ← Complex.norm_real, ← mixedCovariance_difference hXX hXY hYX hYY]
  have hes :
      mixedCovariance μ X X - mixedCovariance μ X Y - mixedCovariance μ Y X + mixedCovariance μ Y Y =
      (mixedCovariance μ X X - lead) - (mixedCovariance μ X Y - lead) -
        (mixedCovariance μ Y X - lead) + (mixedCovariance μ Y Y - lead) := by ring
  rw [hes]
  have ha := norm_sub_le (mixedCovariance μ X X - lead) (mixedCovariance μ X Y - lead)
  have hb := norm_sub_le
    ((mixedCovariance μ X X - lead) - (mixedCovariance μ X Y - lead))
    (mixedCovariance μ Y X - lead)
  have hc := norm_add_le
    ((mixedCovariance μ X X - lead) - (mixedCovariance μ X Y - lead) -
      (mixedCovariance μ Y X - lead)) (mixedCovariance μ Y Y - lead)
  linarith

/-- A compact positive-real-part mass family has the uniform massive
Green bound at each Fourier frequency. -/
theorem greenMultiplier_norm {m : ℂ} {c q : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1) (hm : c ≤ m.re) (hq : 0 ≤ q) :
    ‖(m + (q : ℂ))⁻¹‖ ≤ c⁻¹ * (1 + q)⁻¹ := by
  have hRe : c + q ≤ ‖m + (q : ℂ)‖ := by
    have h := Complex.re_le_norm (m + (q : ℂ))
    rw [Complex.add_re, Complex.ofReal_re] at h
    linarith
  have hprod : c * (1 + q) ≤ ‖m + (q : ℂ)‖ := by
    exact (by nlinarith [mul_nonneg (sub_nonneg.mpr hc₁) hq] : c * (1 + q) ≤ c + q).trans hRe
  rw [norm_inv, ← mul_inv]
  exact inv_anti₀ (by positivity) hprod

/-- Restoring equal exterior Green multipliers to both observations
multiplies their common-noise variance by the squared Green factors. -/
theorem green_energy_factor (a b : ℂ) (X Y : Ω → ℂ) :
    (∫ ω, ‖a * (X ω - Y ω) * b‖ ^ 2 ∂μ) =
      (‖a‖ ^ 2 * ‖b‖ ^ 2) * (∫ ω, ‖X ω - Y ω‖ ^ 2 ∂μ) := by
  simp_rw [norm_mul, mul_pow]
  rw [← integral_const_mul]
  congr 1
  funext ω
  ring

/-- The four tagged Fourier errors, after cancellation and exterior Green
restoration, yield the paper's frequency-dependent variance majorant. -/
theorem commonNoise_green_fourier_bound {X Y : Ω → ℂ} {lead m : ℂ}
    {h ε L C Ωfreq c q₁ q₂ : ℝ} (hh : 0 < h)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hm : c ≤ m.re) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (hXX : Integrable (fun ω ↦ X ω * star (X ω)) μ)
    (hXY : Integrable (fun ω ↦ X ω * star (Y ω)) μ)
    (hYX : Integrable (fun ω ↦ Y ω * star (X ω)) μ)
    (hYY : Integrable (fun ω ↦ Y ω * star (Y ω)) μ)
    (h₁ : ‖mixedCovariance μ X X - lead‖ ≤ C * L ^ 4 * (h ^ 2 * (1 + Real.log Ωfreq) + h * ε ^ 2 * Ωfreq ^ 2))
    (h₂ : ‖mixedCovariance μ X Y - lead‖ ≤ C * L ^ 4 * (h ^ 2 * (1 + Real.log Ωfreq) + h * ε ^ 2 * Ωfreq ^ 2))
    (h₃ : ‖mixedCovariance μ Y X - lead‖ ≤ C * L ^ 4 * (h ^ 2 * (1 + Real.log Ωfreq) + h * ε ^ 2 * Ωfreq ^ 2))
    (h₄ : ‖mixedCovariance μ Y Y - lead‖ ≤ C * L ^ 4 * (h ^ 2 * (1 + Real.log Ωfreq) + h * ε ^ 2 * Ωfreq ^ 2)) :
    h⁻¹ * (∫ ω, ‖(m + (q₁ : ℂ))⁻¹ * (X ω - Y ω) * (m + (q₂ : ℂ))⁻¹‖ ^ 2 ∂μ) ≤
      (4 * C * c⁻¹ ^ 4) * L ^ 4 * ((1 + q₁)⁻¹ ^ 2 * (1 + q₂)⁻¹ ^ 2) *
        (h * (1 + Real.log Ωfreq) + ε ^ 2 * Ωfreq ^ 2) := by
  have hG₁ := greenMultiplier_norm hc hc₁ hm hq₁
  have hG₂ := greenMultiplier_norm hc hc₁ hm hq₂
  have hB := commonNoise_energy_bound hXX hXY hYX hYY h₁ h₂ h₃ h₄
  have hbase : 0 ≤ ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hg₁ := pow_le_pow_left₀ (norm_nonneg _) hG₁ 2
  have hg₂ := pow_le_pow_left₀ (norm_nonneg _) hG₂ 2
  have hG := mul_le_mul hg₁ hg₂ (sq_nonneg _) (sq_nonneg _)
  rw [green_energy_factor]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hG hB hbase (by positivity)) (by positivity)).trans_eq ?_
  field_simp [hh.ne']
  ring

/-- The two formal roles retain their variables even when their numerical
masses agree. The tag is the bidegree of the pair of slot coefficients. -/
def covarianceTag (d : ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 d.1 + Finsupp.single 1 d.2

theorem covarianceTag_injective : Function.Injective covarianceTag := by
  intro d e h
  have h₀ := DFunLike.congr_fun h (0 : Fin 2)
  have h₁ := DFunLike.congr_fun h (1 : Fin 2)
  apply Prod.ext
  · simpa [covarianceTag] using h₀
  · simpa [covarianceTag] using h₁

/-- The monomials retained by the finite two-variable quotient. -/
def covarianceDegrees (M : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (M + 1)).product (Finset.range (M + 1))).filter
    (fun d ↦ d.1 + d.2 ≤ M)

theorem mem_covarianceDegrees {M : ℕ} {d : ℕ × ℕ} :
    d ∈ covarianceDegrees M ↔ d.1 + d.2 ≤ M := by
  rw [covarianceDegrees, Finset.mem_filter]
  refine ⟨And.right, fun h ↦ ⟨Finset.mem_product.mpr ?_, h⟩⟩
  exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩

def taggedArrayPoly (M : ℕ) (B : ℕ × ℕ → ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ d ∈ covarianceDegrees M, MvPolynomial.monomial (covarianceTag d) (B d)

theorem coeff_taggedArrayPoly {M : ℕ} {d : ℕ × ℕ} (B : ℕ × ℕ → ℂ)
    (hd : d ∈ covarianceDegrees M) :
    MvPolynomial.coeff (covarianceTag d) (taggedArrayPoly M B) = B d := by
  rw [taggedArrayPoly, MvPolynomial.coeff_sum, Finset.sum_eq_single d]
  · simp
  · intro j _ hj
    rw [MvPolynomial.coeff_monomial, if_neg (fun h ↦ hj (covarianceTag_injective h))]
  · exact fun hn ↦ (hn hd).elim

def taggedCovariancePoly (μ : Measure Ω) (M : ℕ) (X Y : ℕ → Ω → ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  taggedArrayPoly M (fun d ↦ mixedCovariance μ (X d.1) (Y d.2))

theorem coeff_taggedCovariancePoly {M p q : ℕ} (X Y : ℕ → Ω → ℂ) (h : p + q ≤ M) :
    MvPolynomial.coeff (covarianceTag (p, q)) (taggedCovariancePoly μ M X Y) =
      mixedCovariance μ (X p) (Y q) := by
  exact coeff_taggedArrayPoly _ (mem_covarianceDegrees.mpr h)

/-- The same-noise variance is exactly the coefficient of `z₁^d*z₂^d`
of the four-system polarization, as long as that degree is retained. -/
theorem coeff_taggedCovariance_variance {M d : ℕ} (hd : 2 * d ≤ M)
    {X Y : ℕ → Ω → ℂ}
    (hXX : Integrable (fun ω ↦ X d ω * star (X d ω)) μ)
    (hXY : Integrable (fun ω ↦ X d ω * star (Y d ω)) μ)
    (hYX : Integrable (fun ω ↦ Y d ω * star (X d ω)) μ)
    (hYY : Integrable (fun ω ↦ Y d ω * star (Y d ω)) μ) :
    MvPolynomial.coeff (covarianceTag (d, d))
      (taggedCovariancePoly μ M X X - taggedCovariancePoly μ M X Y -
        taggedCovariancePoly μ M Y X + taggedCovariancePoly μ M Y Y) =
      ((∫ ω, ‖X d ω - Y d ω‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have hd' : d + d ≤ M := by omega
  simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_add, coeff_taggedCovariancePoly _ _ hd']
  exact mixedCovariance_difference hXX hXY hYX hYY

/-- Absolute coefficient norm on the retained monomials. -/
def taggedCovarianceNorm (M : ℕ) (U : MvPolynomial (Fin 2) ℂ) : ℝ :=
  ∑ d ∈ covarianceDegrees M, ‖MvPolynomial.coeff (covarianceTag d) U‖

theorem taggedCovarianceCoeff_norm_le {M : ℕ} {d : ℕ × ℕ} (hd : d.1 + d.2 ≤ M)
    (U : MvPolynomial (Fin 2) ℂ) :
    ‖MvPolynomial.coeff (covarianceTag d) U‖ ≤ taggedCovarianceNorm M U :=
  Finset.single_le_sum (f := fun b ↦ ‖MvPolynomial.coeff (covarianceTag b) U‖)
    (fun _ _ ↦ norm_nonneg _) (mem_covarianceDegrees.mpr hd)

theorem covarianceTag_add (d e : ℕ × ℕ) :
    covarianceTag (d + e) = covarianceTag d + covarianceTag e := by
  ext i
  fin_cases i <;> simp [covarianceTag]

/-- In the retained triangle the product coefficients are the ordinary
discrete convolution of the two arrays. -/
theorem coeff_taggedArrayPoly_mul (M : ℕ) (F G : ℕ × ℕ → ℂ) (d : ℕ × ℕ) :
    MvPolynomial.coeff (covarianceTag d) (taggedArrayPoly M F * taggedArrayPoly M G) =
      ∑ a ∈ covarianceDegrees M, ∑ b ∈ covarianceDegrees M,
        if a + b = d then F a * G b else 0 := by
  simp_rw [taggedArrayPoly, Finset.sum_mul, Finset.mul_sum, MvPolynomial.coeff_sum,
    MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial, ← covarianceTag_add]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [covarianceTag_injective.eq_iff]

/-- The absolute coefficient norm of the multiplication projected to the
finite triangular quotient is submultiplicative with constant one. -/
theorem taggedCovarianceNorm_mul (M : ℕ) (F G : ℕ × ℕ → ℂ) :
    taggedCovarianceNorm M (taggedArrayPoly M F * taggedArrayPoly M G) ≤
      taggedCovarianceNorm M (taggedArrayPoly M F) * taggedCovarianceNorm M (taggedArrayPoly M G) := by
  let D := covarianceDegrees M
  let f (a b d : ℕ × ℕ) := if a + b = d then ‖F a‖ * ‖G b‖ else 0
  have hterm (a b : ℕ × ℕ) : (∑ d ∈ D, f a b d) ≤ ‖F a‖ * ‖G b‖ := by
    by_cases h : a + b ∈ D
    · rw [Finset.sum_eq_single (a + b)]
      · simp [f]
      · intro d _ hd
        simp [f, Ne.symm hd]
      · exact fun hn ↦ (hn h).elim
    · have hzero : (∑ d ∈ D, f a b d) = 0 := by
        apply Finset.sum_eq_zero
        intro d hd
        have hne : a + b ≠ d := fun he ↦ h (he.symm ▸ hd)
        simp [f, hne]
      rw [hzero]
      positivity
  have hnorm (B : ℕ × ℕ → ℂ) :
      taggedCovarianceNorm M (taggedArrayPoly M B) = ∑ d ∈ D, ‖B d‖ :=
    Finset.sum_congr rfl fun d hd ↦ congrArg norm (coeff_taggedArrayPoly B hd)
  rw [hnorm F, hnorm G, taggedCovarianceNorm]
  simp_rw [coeff_taggedArrayPoly_mul]
  change (∑ d ∈ D, ‖∑ a ∈ D, ∑ b ∈ D, if a + b = d then F a * G b else 0‖) ≤ _
  calc
    _ ≤ ∑ d ∈ D, ∑ a ∈ D, ∑ b ∈ D, f a b d := by
      apply Finset.sum_le_sum
      intro d _
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro a _
      refine (norm_sum_le _ _).trans_eq ?_
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : a + b = d <;> simp [f, h, norm_mul]
    _ = ∑ a ∈ D, ∑ b ∈ D, ∑ d ∈ D, f a b d := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ ≤ ∑ a ∈ D, ∑ b ∈ D, ‖F a‖ * ‖G b‖ :=
      Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hterm a b
    _ = _ := by simp_rw [Finset.sum_mul, Finset.mul_sum]

/-- Degree-`d` common-noise comparison from four actual Fourier covariance
polynomials. The common profile cancels after coefficient extraction, and the
Green factors are restored only afterwards. -/
theorem commonNoise_fixedDegree_fourier {X Y : ℕ → Ω → ℂ} {m : ℂ}
    {P : MvPolynomial (Fin 2) ℂ} {M d : ℕ} (hd : 2 * d ≤ M)
    {h ε L C Ωfreq c q₁ q₂ : ℝ} (hh : 0 < h)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hm : c ≤ m.re) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (hXX : Integrable (fun ω ↦ X d ω * star (X d ω)) μ)
    (hXY : Integrable (fun ω ↦ X d ω * star (Y d ω)) μ)
    (hYX : Integrable (fun ω ↦ Y d ω * star (X d ω)) μ)
    (hYY : Integrable (fun ω ↦ Y d ω * star (Y d ω)) μ)
    (h₁ : taggedCovarianceNorm M (taggedCovariancePoly μ M X X - P) ≤
      C * L ^ 4 * (h ^ 2 * (1 + Real.log Ωfreq) + h * ε ^ 2 * Ωfreq ^ 2))
    (h₂ : taggedCovarianceNorm M (taggedCovariancePoly μ M X Y - P) ≤
      C * L ^ 4 * (h ^ 2 * (1 + Real.log Ωfreq) + h * ε ^ 2 * Ωfreq ^ 2))
    (h₃ : taggedCovarianceNorm M (taggedCovariancePoly μ M Y X - P) ≤
      C * L ^ 4 * (h ^ 2 * (1 + Real.log Ωfreq) + h * ε ^ 2 * Ωfreq ^ 2))
    (h₄ : taggedCovarianceNorm M (taggedCovariancePoly μ M Y Y - P) ≤
      C * L ^ 4 * (h ^ 2 * (1 + Real.log Ωfreq) + h * ε ^ 2 * Ωfreq ^ 2)) :
    h⁻¹ * (∫ ω, ‖(m + (q₁ : ℂ))⁻¹ * (X d ω - Y d ω) * (m + (q₂ : ℂ))⁻¹‖ ^ 2 ∂μ) ≤
      (4 * C * c⁻¹ ^ 4) * L ^ 4 * ((1 + q₁)⁻¹ ^ 2 * (1 + q₂)⁻¹ ^ 2) *
        (h * (1 + Real.log Ωfreq) + ε ^ 2 * Ωfreq ^ 2) := by
  have hd' : d + d ≤ M := by omega
  let lead := MvPolynomial.coeff (covarianceTag (d, d)) P
  have hc' (U V : ℕ → Ω → ℂ) :
      ‖mixedCovariance μ (U d) (V d) - lead‖ ≤
        taggedCovarianceNorm M (taggedCovariancePoly μ M U V - P) := by
    rw [← coeff_taggedCovariancePoly U V hd']
    change ‖MvPolynomial.coeff (covarianceTag (d, d)) (taggedCovariancePoly μ M U V) -
      MvPolynomial.coeff (covarianceTag (d, d)) P‖ ≤ _
    rw [← MvPolynomial.coeff_sub]
    exact taggedCovarianceCoeff_norm_le hd' _
  exact commonNoise_green_fourier_bound hh hc hc₁ hm hq₁ hq₂ hXX hXY hYX hYY
    ((hc' X X).trans h₁) ((hc' X Y).trans h₂) ((hc' Y X).trans h₃) ((hc' Y Y).trans h₄)

end CommonNoise

section SobolevSummation

/-- The two massive factors give at least four powers of decay in the
combined frequency. After weighting by `H⁻⁵`, the logarithmic and
quadratic errors are both summable in eight dimensions. -/
theorem tagged_sobolev_weight {q₁ q₂ h ε : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hh : 0 ≤ h) :
    let b := 1 + q₁ + q₂
    b⁻¹ ^ 5 * ((1 + q₁)⁻¹ ^ 2 * (1 + q₂)⁻¹ ^ 2) *
      (h * (1 + Real.log (Real.sqrt b)) + ε ^ 2 * (Real.sqrt b) ^ 2) ≤
      (h + ε ^ 2) * b⁻¹ ^ 6 := by
  let b := 1 + q₁ + q₂
  have hb₁ : 1 ≤ b := by dsimp [b]; linarith
  have hb : 0 < b := zero_lt_one.trans_le hb₁
  have hgreen : (1 + q₁)⁻¹ ^ 2 * (1 + q₂)⁻¹ ^ 2 ≤ b⁻¹ ^ 2 := by
    rw [← mul_pow, ← mul_inv]
    have h := inv_anti₀ hb (show b ≤ (1 + q₁) * (1 + q₂) by
      dsimp [b]
      nlinarith [mul_nonneg hq₁ hq₂])
    exact pow_le_pow_left₀ (by positivity) h 2
  have hlog : 1 + Real.log (Real.sqrt b) ≤ b := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hb)
    have hsq := Real.sq_sqrt hb.le
    have hbb : b ≤ b ^ 2 := by nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hb₁)]
    have hs : Real.sqrt b ≤ b := (sq_le_sq₀ (Real.sqrt_nonneg b) hb.le).mp (hsq.trans_le hbb)
    exact (by linarith : 1 + Real.log (Real.sqrt b) ≤ Real.sqrt b).trans hs
  have hlog₀ : 0 ≤ Real.log (Real.sqrt b) :=
    Real.log_nonneg (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hb₁)
  have herror : h * (1 + Real.log (Real.sqrt b)) + ε ^ 2 * (Real.sqrt b) ^ 2 ≤
      (h + ε ^ 2) * b := by
    rw [Real.sq_sqrt hb.le, add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hlog hh) _
  dsimp only
  change b⁻¹ ^ 5 * ((1 + q₁)⁻¹ ^ 2 * (1 + q₂)⁻¹ ^ 2) *
      (h * (1 + Real.log (Real.sqrt b)) + ε ^ 2 * (Real.sqrt b) ^ 2) ≤ _
  calc
    _ ≤ b⁻¹ ^ 5 * (b⁻¹ ^ 2) * ((h + ε ^ 2) * b) := by
      gcongr
    _ = _ := by
      change b⁻¹ ^ 5 * b⁻¹ ^ 2 * ((h + ε ^ 2) * b) = (h + ε ^ 2) * b⁻¹ ^ 6
      field_simp [hb.ne']
      ring

/-- The normalized Fourier lattice sum has the global (L^4) factor
in the second moment. This is the (H^{-5})-energy form of the
fixed-degree comparison. -/
theorem tagged_sobolev_lattice :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ {L C h ε : ℝ}, 1 ≤ L → 0 ≤ C → 0 ≤ h →
      ∀ (q₁ q₂ V : Grid 8 → ℝ),
      (∀ k, 0 ≤ q₁ k ∧ 0 ≤ q₂ k ∧
        q₁ k + q₂ k = ∑ j : Fin 8, (gridPoint (2 * Real.pi / L) k j) ^ 2) →
      (∀ k, V k ≤ C * L ^ 4 * ((1 + q₁ k)⁻¹ ^ 2 * (1 + q₂ k)⁻¹ ^ 2) *
        (h * (1 + Real.log (Real.sqrt (1 + q₁ k + q₂ k))) + ε ^ 2 * (1 + q₁ k + q₂ k))) →
      ENNReal.ofReal (L⁻¹ ^ 8) *
        (∑' k : Grid 8, ENNReal.ofReal ((1 + q₁ k + q₂ k)⁻¹ ^ 5 * V k)) ≤
        B * ENNReal.ofReal (C * L ^ 4 * (h + ε ^ 2)) := by
  obtain ⟨B, hB, hsum⟩ := normalized_period_lattice (n := 8) (s := 12) (by norm_num)
  refine ⟨B, hB, ?_⟩
  intro L C h ε hL hC hh q₁ q₂ V hq hV
  let F := ENNReal.ofReal (C * L ^ 4 * (h + ε ^ 2))
  let A (k : Grid 8) : ℝ≥0∞ := ENNReal.ofReal
    ((1 + ∑ j : Fin 8, (gridPoint (2 * Real.pi / L) k j) ^ 2) ^ (-(12 : ℝ) / 2))
  have hbound : ENNReal.ofReal (L⁻¹ ^ 8) * (∑' k : Grid 8, A k) ≤ B := by
    simpa only [A, Pi.zero_apply, sub_zero] using hsum L hL (0 : Coordinates 8)
  have hpoint (k : Grid 8) :
      ENNReal.ofReal ((1 + q₁ k + q₂ k)⁻¹ ^ 5 * V k) ≤ F * A k := by
    obtain ⟨h₁, h₂, hk⟩ := hq k
    let b := 1 + q₁ k + q₂ k
    have hb : 0 < b := by dsimp [b]; positivity
    have hweighted := tagged_sobolev_weight (ε := ε) h₁ h₂ hh
    change b⁻¹ ^ 5 * _ * (h * (1 + Real.log (Real.sqrt b)) + ε ^ 2 * (Real.sqrt b) ^ 2) ≤ _ at hweighted
    rw [Real.sq_sqrt hb.le] at hweighted
    have hA : A k = ENNReal.ofReal (b⁻¹ ^ 6) := by
      dsimp [A]
      rw [← hk, ← add_assoc, show -(12 : ℝ) / 2 = -(6 : ℝ) by norm_num,
        Real.rpow_neg hb.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, inv_pow]
    rw [hA]
    dsimp [F]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ C * L ^ 4 * (h + ε ^ 2))]
    apply ENNReal.ofReal_le_ofReal
    calc
      b⁻¹ ^ 5 * V k ≤ b⁻¹ ^ 5 * _ :=
        mul_le_mul_of_nonneg_left (hV k) (by positivity)
      _ = C * L ^ 4 * (b⁻¹ ^ 5 * ((1 + q₁ k)⁻¹ ^ 2 * (1 + q₂ k)⁻¹ ^ 2) *
          (h * (1 + Real.log (Real.sqrt b)) + ε ^ 2 * b)) := by ring
      _ ≤ C * L ^ 4 * ((h + ε ^ 2) * b⁻¹ ^ 6) :=
        mul_le_mul_of_nonneg_left hweighted (by positivity)
      _ = _ := by ring
  refine (mul_le_mul_left' (ENNReal.tsum_le_tsum hpoint) _).trans ?_
  change _ ≤ B * F
  rw [ENNReal.tsum_mul_left, mul_left_comm, mul_comm B F]
  exact mul_le_mul_left' hbound F

end SobolevSummation

end PAM4D
