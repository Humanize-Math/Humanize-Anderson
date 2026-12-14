import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace PAM4D

section Semigroup

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The variational lowest eigenvalue is Lipschitz in a uniformly bounded
change of its Rayleigh quotient on the common unit domain. -/
theorem rayleigh_inf_lipschitz {ι : Type*} [Nonempty ι] (f g : ι → ℝ) (bound : ℝ)
    (hf : BddBelow (range f)) (hg : BddBelow (range g))
    (hquotients : ∀ i, |f i - g i| ≤ bound) :
    |sInf (range f) - sInf (range g)| ≤ bound := by
  have hlower (F G : ι → ℝ) (hF : BddBelow (range F))
      (hpair : ∀ i, F i - G i ≤ bound) : sInf (range F) - bound ≤ sInf (range G) := by
    apply le_csInf (range_nonempty G)
    rintro z ⟨i, rfl⟩
    have hF_inf := csInf_le hF (mem_range_self i)
    linarith [hpair i]
  have h₁ := hlower f g hf (fun i => (abs_le.mp (hquotients i)).2)
  have h₂ := hlower g f hg (fun i => by linarith [(abs_le.mp (hquotients i)).1])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A right parametrix with residual norm below one excludes a unit null vector.
The domain of the potentially unbounded operator is represented by a submodule. -/
theorem no_unit_null_vector {D : Submodule 𝕜 H}
    (A : D →ₗ[𝕜] H) (P : H →ₗ[𝕜] D) (T : H →L[𝕜] H)
    (hsymm : ∀ x y : D, ⟪(x : H), A y⟫_𝕜 = ⟪A x, (y : H)⟫_𝕜)
    (hparametrix : ∀ f, A (P f) = f + T f) (hsmall : ‖T‖ < 1)
    (f : D) (hunit : ‖(f : H)‖ = 1) (hzero : A f = 0) : False := by
  have hcancel : (1 : 𝕜) + ⟪(f : H), T f⟫_𝕜 = 0 := by
    calc
      (1 : 𝕜) + ⟪(f : H), T f⟫_𝕜 = ⟪(f : H), (f : H) + T f⟫_𝕜 := by
        rw [inner_add_right, inner_self_eq_norm_sq_to_K, hunit]
        norm_num
      _ = ⟪(f : H), A (P f)⟫_𝕜 := by rw [hparametrix]
      _ = 0 := by rw [hsymm, hzero, inner_zero_left]
  have hone : ‖⟪(f : H), T f⟫_𝕜‖ = 1 := by
    have hneg : ⟪(f : H), T f⟫_𝕜 = -(1 : 𝕜) := by
      linear_combination hcancel
    rw [hneg, norm_neg, norm_one]
  have hbound := norm_inner_le_norm (𝕜 := 𝕜) (f : H) (T f)
  rw [hone, hunit, one_mul] at hbound
  have hTf := T.le_opNorm (f : H)
  rw [hunit, mul_one] at hTf
  exact (not_le_of_gt hsmall) (hbound.trans hTf)

/-- Positivity of the lowest eigenvalue throughout the coupling path.
Here continuity and existence of a normalized zero eigenvector follow from the
compact-resolvent spectral realization of the article's finite-cutoff operator. -/
theorem positive_lowest_eigenvalue {D : Submodule 𝕜 H}
    (A : ℝ → D →ₗ[𝕜] H) (P : ℝ → H →ₗ[𝕜] D) (T : ℝ → H →L[𝕜] H)
    (lowest : ℝ → ℝ) (hcont : ContinuousOn lowest (Icc 0 1))
    (hinitial : 0 < lowest 0)
    (hsymm : ∀ v ∈ Icc (0 : ℝ) 1, ∀ x y : D,
      ⟪(x : H), A v y⟫_𝕜 = ⟪A v x, (y : H)⟫_𝕜)
    (hparametrix : ∀ v ∈ Icc (0 : ℝ) 1, ∀ f, A v (P v f) = f + T v f)
    (hsmall : ∀ v ∈ Icc (0 : ℝ) 1, ‖T v‖ < 1)
    (hzeroMode : ∀ v ∈ Icc (0 : ℝ) 1,
      lowest v = 0 → ∃ f : D, ‖(f : H)‖ = 1 ∧ A v f = 0) :
    ∀ v ∈ Icc (0 : ℝ) 1, 0 < lowest v := by
  intro v hv
  by_contra! hnonpos
  have hsubset : Icc (0 : ℝ) v ⊆ Icc 0 1 := fun _ h => ⟨h.1, h.2.trans hv.2⟩
  have hbetween : (0 : ℝ) ∈ Icc (lowest v) (lowest 0) := ⟨hnonpos, hinitial.le⟩
  obtain ⟨w, hw, hval⟩ :=
    intermediate_value_Icc' hv.1 (hcont.mono hsubset) hbetween
  have hw' := hsubset hw
  obtain ⟨f, hunit, hzero⟩ := hzeroMode w hw' hval
  exact no_unit_null_vector (A w) (P w) (T w) (hsymm w hw')
    (hparametrix w hw') (hsmall w hw') f hunit hzero

/-- Resolvent comparison with a finite parametrix taking values in the
operator domain. The left inverse is supplied by the spectral resolvent. -/
theorem resolvent_sub_parametrix {D : Submodule 𝕜 H}
    (A : D →ₗ[𝕜] H) (Pdomain : H →ₗ[𝕜] D) (R P T : H →L[𝕜] H)
    (hP : ∀ f, P f = (Pdomain f : H)) (hleft : ∀ u : D, R (A u) = (u : H))
    (hparametrix : ∀ f, A (Pdomain f) = f + T f) :
    R - P = -(R.comp T) := by
  ext f
  have h := hleft (Pdomain f)
  rw [hparametrix, map_add, ← hP] at h
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.comp_apply]
  rw [← h, sub_add_cancel_left]

theorem norm_resolvent_sub_parametrix {D : Submodule 𝕜 H}
    (A : D →ₗ[𝕜] H) (Pdomain : H →ₗ[𝕜] D) (R P T : H →L[𝕜] H)
    (hP : ∀ f, P f = (Pdomain f : H)) (hleft : ∀ u : D, R (A u) = (u : H))
    (hparametrix : ∀ f, A (Pdomain f) = f + T f) :
    ‖R - P‖ ≤ ‖R‖ * ‖T‖ := by
  rw [resolvent_sub_parametrix A Pdomain R P T hP hleft hparametrix, norm_neg]
  exact R.opNorm_comp_le T

end Semigroup

/-- The floor cutoff retains the geometric-tail power used in the paper. -/
theorem coupling_cutoff_power {ε b : ℝ} (hε : 0 < ε) (hεle : ε ≤ 1)
    (hb : 0 ≤ b) (hbsmall : b ≤ Real.exp (-20)) :
    b ^ ⌊|Real.log ε|⌋₊ ≤ Real.exp 20 * ε ^ 20 := by
  let N := ⌊|Real.log ε|⌋₊
  have hlog : Real.log ε ≤ 0 := (Real.log_nonpos_iff hε.le).mpr hεle
  have hN : -Real.log ε < (N : ℝ) + 1 := by
    simpa only [N, abs_of_nonpos hlog] using Nat.lt_floor_add_one |Real.log ε|
  calc
    b ^ N ≤ (Real.exp (-20)) ^ N := by gcongr
    _ = Real.exp ((N : ℝ) * (-20)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (20 + 20 * Real.log ε) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 20 * ε ^ 20 := by
      rw [Real.exp_add]
      exact congrArg (fun x => Real.exp 20 * x)
        ((Real.exp_nat_mul (Real.log ε) 20).trans (by rw [Real.exp_log hε]))

/-- The two period costs in the residual and semigroup comparison. -/
theorem uniform_residual_powers {ε L tail : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    (hperiod : L ≤ ε⁻¹ ^ 2) (htail : tail ≤ Real.exp 20 * ε ^ 20) :
    L ^ 3 * ε⁻¹ ^ 5 * tail ≤ Real.exp 20 * ε ^ 9 ∧
    L ^ 5 * ε⁻¹ ^ 5 * tail ≤ Real.exp 20 * ε ^ 5 := by
  have hbound (k : ℕ) :
      L ^ k * ε⁻¹ ^ 5 * tail ≤ (ε⁻¹ ^ 2) ^ k * ε⁻¹ ^ 5 * (Real.exp 20 * ε ^ 20) := by
    calc
      _ ≤ L ^ k * ε⁻¹ ^ 5 * (Real.exp 20 * ε ^ 20) := by
        gcongr
      _ ≤ _ := by gcongr
  constructor
  · refine (hbound 3).trans_eq ?_
    field_simp [hε.ne']
    ring
  · refine (hbound 5).trans_eq ?_
    field_simp [hε.ne']
    ring

section FeynmanKac

/-- Pointwise killed-path and winding comparison. The cover kernel is the
zero-winding term, and the same killed kernel is subtracted from both covers. -/
theorem killed_winding_pointwise {whole cover torus killed winding : ℝ}
    (hwhole : killed ≤ whole) (hcover : killed ≤ cover) (hwinding : 0 ≤ winding)
    (hwindingIdentity : torus = cover + winding) :
    |whole - torus| ≤ (whole - killed) + (cover - killed) + winding := by
  rw [hwindingIdentity, abs_le]
  constructor <;> linarith

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

/-- Separate the interior product box from its complement. For a symmetric
nonnegative integrand the two exterior marginals have the same integral. -/
theorem symmetric_box_integral (I : Set X) (F : X × X → ℝ≥0∞)
    (hF : Measurable F) (hsymm : ∀ x y, F (x, y) = F (y, x)) :
    (∫⁻ z, F z ∂μ.prod μ) ≤
      (∫⁻ x in I, ∫⁻ y in I, F (x, y) ∂μ ∂μ) +
      2 * (∫⁻ x in Iᶜ, ∫⁻ y, F (x, y) ∂μ ∂μ) := by
  have hcover : (I ×ˢ I) ∪ ((Iᶜ ×ˢ univ) ∪ (univ ×ˢ Iᶜ)) = univ := by
    ext ⟨x, y⟩
    by_cases hx : x ∈ I <;> by_cases hy : y ∈ I <;> simp [hx, hy]
  have hflip : (∫⁻ z in univ ×ˢ Iᶜ, F z ∂μ.prod μ) =
      (∫⁻ x in Iᶜ, ∫⁻ y, F (x, y) ∂μ ∂μ) := by
    rw [setLIntegral_prod_symm F hF.aemeasurable, Measure.restrict_univ]
    exact lintegral_congr fun y => lintegral_congr fun x => hsymm x y
  calc
    (∫⁻ z, F z ∂μ.prod μ) =
        ∫⁻ z in (I ×ˢ I) ∪ ((Iᶜ ×ˢ univ) ∪ (univ ×ˢ Iᶜ)), F z ∂μ.prod μ := by
      rw [hcover, Measure.restrict_univ]
    _ ≤ (∫⁻ z in I ×ˢ I, F z ∂μ.prod μ) +
        ∫⁻ z in (Iᶜ ×ˢ univ) ∪ (univ ×ˢ Iᶜ), F z ∂μ.prod μ :=
      lintegral_union_le F _ _
    _ ≤ (∫⁻ z in I ×ˢ I, F z ∂μ.prod μ) +
        ((∫⁻ z in Iᶜ ×ˢ univ, F z ∂μ.prod μ) +
          (∫⁻ z in univ ×ˢ Iᶜ, F z ∂μ.prod μ)) := by
      gcongr
      exact lintegral_union_le F _ _
    _ = _ := by
      rw [hflip, setLIntegral_prod F hF.aemeasurable, setLIntegral_prod F hF.aemeasurable,
        Measure.restrict_univ, two_mul]

/-- Spatial step in the weighted Feynman–Kac comparison. The first three
row bounds come from the two killed-path errors and the winding sum. The
exterior row bound and the weighted tail are supplied separately. -/
theorem weighted_fk_spatial_bound (I : Set X) (hI : MeasurableSet I)
    (w : X → ℝ≥0∞) (hw : Measurable w) (hwle : ∀ y, w y ≤ 1)
    (whole cover torus killed winding : X → X → ℝ)
    (hwhole : Measurable (fun z : X × X => whole z.1 z.2))
    (hcover : Measurable (fun z : X × X => cover z.1 z.2))
    (htorus : Measurable (fun z : X × X => torus z.1 z.2))
    (hkilled : Measurable (fun z : X × X => killed z.1 z.2))
    (hwholeNonneg : ∀ x y, 0 ≤ whole x y) (htorusNonneg : ∀ x y, 0 ≤ torus x y)
    (hwholeSymm : ∀ x y, whole x y = whole y x)
    (htorusSymm : ∀ x y, torus x y = torus y x)
    (hwholeKilled : ∀ x ∈ I, ∀ y ∈ I, killed x y ≤ whole x y)
    (hcoverKilled : ∀ x ∈ I, ∀ y ∈ I, killed x y ≤ cover x y)
    (hwindNonneg : ∀ x ∈ I, ∀ y ∈ I, 0 ≤ winding x y)
    (hwindIdentity : ∀ x ∈ I, ∀ y ∈ I, torus x y = cover x y + winding x y)
    (eWhole eCover eWind tail : ℝ≥0∞) (rowMajorant : X → ℝ≥0∞)
    (hrowWhole : ∀ x ∈ I,
      (∫⁻ y in I, ENNReal.ofReal (whole x y - killed x y) ∂μ) ≤ eWhole)
    (hrowCover : ∀ x ∈ I,
      (∫⁻ y in I, ENNReal.ofReal (cover x y - killed x y) ∂μ) ≤ eCover)
    (hrowWinding : ∀ x ∈ I, (∫⁻ y in I, ENNReal.ofReal (winding x y) ∂μ) ≤ eWind)
    (hrowMajorant : ∀ x ∉ I,
      (∫⁻ y, w y * ENNReal.ofReal (whole x y + torus x y) ∂μ) ≤ rowMajorant x)
    (htail : (∫⁻ x in Iᶜ, w x * rowMajorant x ∂μ) ≤ tail) :
    (∫⁻ z, w z.1 * (w z.2 * ENNReal.ofReal |whole z.1 z.2 - torus z.1 z.2|) ∂μ.prod μ) ≤
      (eWhole + eCover + eWind) * (∫⁻ x in I, w x ∂μ) + 2 * tail := by
  let F : X × X → ℝ≥0∞ := fun z =>
    w z.1 * (w z.2 * ENNReal.ofReal |whole z.1 z.2 - torus z.1 z.2|)
  have habs : Measurable (fun z : X × X => |whole z.1 z.2 - torus z.1 z.2|) :=
    continuous_abs.measurable.comp (hwhole.sub htorus)
  have hF : Measurable F := by
    exact (hw.comp measurable_fst).mul ((hw.comp measurable_snd).mul
      habs.ennreal_ofReal)
  have hrowMeas (x : X) :
      Measurable (fun y => w y * ENNReal.ofReal |whole x y - torus x y|) :=
    hw.mul (habs.comp measurable_prodMk_left).ennreal_ofReal
  have hsymm (x y : X) : F (x, y) = F (y, x) := by
    change w x * (w y * _) = w y * (w x * _)
    rw [← hwholeSymm x y, ← htorusSymm x y, mul_left_comm (w x) (w y)]
  refine (symmetric_box_integral I F hF hsymm).trans (add_le_add ?_ (mul_le_mul_left' ?_ 2))
  · have hrow (x : X) (hx : x ∈ I) :
        (∫⁻ y in I, w y * ENNReal.ofReal |whole x y - torus x y| ∂μ) ≤
          eWhole + eCover + eWind := by
      let a := fun y => ENNReal.ofReal (whole x y - killed x y)
      let b := fun y => ENNReal.ofReal (cover x y - killed x y)
      let c := fun y => ENNReal.ofReal (winding x y)
      have ha : Measurable a := ((hwhole.sub hkilled).comp measurable_prodMk_left).ennreal_ofReal
      have hb : Measurable b := ((hcover.sub hkilled).comp measurable_prodMk_left).ennreal_ofReal
      calc
        _ ≤ ∫⁻ y in I, (a y + b y) + c y ∂μ := by
          apply setLIntegral_mono' hI
          intro y hy
          calc
            w y * ENNReal.ofReal |whole x y - torus x y| ≤
                1 * ENNReal.ofReal |whole x y - torus x y| := mul_le_mul_right' (hwle y) _
            _ ≤ (a y + b y) + c y := by
              rw [one_mul]
              dsimp only [a, b, c]
              rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hwholeKilled x hx y hy))
                (sub_nonneg.mpr (hcoverKilled x hx y hy)),
                ← ENNReal.ofReal_add (add_nonneg (sub_nonneg.mpr (hwholeKilled x hx y hy))
                  (sub_nonneg.mpr (hcoverKilled x hx y hy))) (hwindNonneg x hx y hy)]
              exact ENNReal.ofReal_le_ofReal (killed_winding_pointwise
                (hwholeKilled x hx y hy) (hcoverKilled x hx y hy) (hwindNonneg x hx y hy)
                (hwindIdentity x hx y hy))
        _ ≤ _ := by
          rw [lintegral_add_left (ha.add hb), lintegral_add_left ha]
          exact add_le_add (add_le_add (hrowWhole x hx) (hrowCover x hx)) (hrowWinding x hx)
    rw [← lintegral_const_mul _ hw]
    apply setLIntegral_mono' hI
    intro x hx
    change (∫⁻ y in I, w x * (w y * ENNReal.ofReal |whole x y - torus x y|) ∂μ) ≤ _
    rw [lintegral_const_mul _ (hrowMeas x), mul_comm _ (w x)]
    exact mul_le_mul_left' (hrow x hx) _
  · refine le_trans ?_ htail
    apply setLIntegral_mono' hI.compl
    intro x hx
    change (∫⁻ y, w x * (w y * ENNReal.ofReal |whole x y - torus x y|) ∂μ) ≤ _
    rw [lintegral_const_mul _ (hrowMeas x)]
    apply mul_le_mul_left' _ (w x)
    refine (lintegral_mono ?_).trans (hrowMajorant x hx)
    intro y
    apply mul_le_mul_left' (ENNReal.ofReal_le_ofReal _) (w y)
    apply abs_le.mpr
    have h₁ := hwholeNonneg x y
    have h₂ := htorusNonneg x y
    constructor <;> linarith

/-- Sum all winding cells at once by disjointness. A single Brownian endpoint
event bounds their total measure. -/
theorem winding_cells_measure_le {ι : Type*} [Countable ι] (ν : Measure X)
    (cells : ι → Set X) (far : Set X) (hcells : ∀ i, MeasurableSet (cells i))
    (hdisj : Pairwise (fun i j => Disjoint (cells i) (cells j)))
    (hfar : ∀ i, cells i ⊆ far) :
    (∑' i, ν (cells i)) ≤ ν far := by
  rw [← measure_iUnion hdisj hcells]
  exact measure_mono (iUnion_subset hfar)

/-- Integrating the spatial bound against a compact time cutoff multiplies it
by the `L¹` integral of the cutoff. The upper bound is needed only where the
cutoff is nonzero. -/
theorem cutoff_spatial_integral {T : Type*} [MeasurableSpace T] (ν : Measure T)
    (F : T × X → ℝ≥0∞) (hF : Measurable F) (χ : T → ℝ≥0∞) (hχ : Measurable χ)
    (bound : ℝ≥0∞) (hbound : ∀ t, χ t ≠ 0 → (∫⁻ z, F (t, z) ∂μ) ≤ bound) :
    (∫⁻ tz, χ tz.1 * F tz ∂ν.prod μ) ≤ bound * (∫⁻ t, χ t ∂ν) := by
  have hMeas : Measurable (fun tz : T × X => χ tz.1 * F tz) :=
    (hχ.comp measurable_fst).mul hF
  rw [lintegral_prod _ hMeas.aemeasurable,
    ← lintegral_const_mul _ hχ]
  apply lintegral_mono
  intro t
  change (∫⁻ y, χ t * F (t, y) ∂μ) ≤ bound * χ t
  have hsection : Measurable (fun y => F (t, y)) := hF.comp measurable_prodMk_left
  rw [lintegral_const_mul _ hsection, mul_comm bound]
  by_cases ht : χ t = 0
  · simp [ht]
  exact mul_le_mul_left' (hbound t ht) _

end FeynmanKac

/-- The cell-envelope logarithm gives a linear spatial growth bound after
rescaling by `ε²`. This is the deterministic step in the simultaneous
Gaussian envelope. -/
theorem gaussian_envelope_log_bound {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x)
    (hlog : 1 ≤ -Real.log ε) :
    Real.sqrt (1 + (-Real.log ε)⁻¹ * Real.log (2 + x)) ≤ 3 + ε ^ 2 * x := by
  let r := ε ^ 2 * x
  have hr : 0 ≤ r := mul_nonneg (sq_nonneg _) hx
  have hεle : ε ≤ 1 := (Real.log_nonpos_iff hε.le).mp (by linarith)
  have hεsq : ε ^ 2 ≤ 1 := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hεle)]
  have hxcomp : ε ^ 2 * (2 + x) ≤ 2 + r := by dsimp [r]; nlinarith
  have hlogcomp := Real.log_le_log (show 0 < ε ^ 2 * (2 + x) by positivity) hxcomp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlogcomp
  norm_num at hlogcomp
  have hlogr : 0 ≤ Real.log (2 + r) := Real.log_nonneg (by linarith)
  have hℓ : 0 < -Real.log ε := by linarith
  have hration : Real.log (2 + x) / (-Real.log ε) ≤ 2 + Real.log (2 + r) := by
    apply (div_le_iff₀ hℓ).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hlog) hlogr]
  have hlogLinear := Real.log_le_sub_one_of_pos (show 0 < 2 + r by linarith)
  rw [Real.sqrt_le_iff, mul_comm ((-Real.log ε)⁻¹), ← div_eq_mul_inv]
  constructor
  · change 0 ≤ 3 + r
    linarith
  · change 1 + Real.log (2 + x) / (-Real.log ε) ≤ (3 + r) ^ 2
    nlinarith [sq_nonneg r]

/-- Sum the Gaussian bad-cell probabilities for the infinite and periodic
fields. The infinite-cell lattice sum costs `ε⁻⁴`; the finite cover of
the period `ε⁻²` costs `ε⁻¹²`. The Gaussian cell tail and the two covering
estimates are the inputs to this measure bound. -/
theorem gaussian_envelope_union_bound {Ω ι J : Type*} [MeasurableSpace Ω]
    [Countable ι] [Fintype J] (ν : Measure Ω)
    (globalBad : ι → Set Ω) (periodicBad : J → Set Ω) (profile : ι → ℝ≥0∞)
    {ε α K C D : ℝ} (hε : 0 < ε) (hεle : ε ≤ 1) (hα : 14 ≤ α)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hglobal : ∀ i, ν (globalBad i) ≤ ENNReal.ofReal (K * ε ^ α) * profile i)
    (hperiodic : ∀ j, ν (periodicBad j) ≤ ENNReal.ofReal (K * ε ^ α))
    (hprofile : (∑' i, profile i) ≤ ENNReal.ofReal (C * ε ^ (-(4 : ℝ))))
    (hcount : (Fintype.card J : ℝ≥0∞) ≤ ENNReal.ofReal (D * ε ^ (-(12 : ℝ)))) :
    ν ((⋃ i, globalBad i) ∪ (⋃ j, periodicBad j)) ≤ ENNReal.ofReal (K * (C + D) * ε ^ 2) := by
  let rate := ENNReal.ofReal (K * ε ^ α)
  have hscale {m d : ℝ} (hm : 0 ≤ m) (hd : 2 ≤ α - d) :
      rate * ENNReal.ofReal (m * ε ^ (-d)) ≤ ENNReal.ofReal (K * m * ε ^ 2) := by
    rw [show rate = ENNReal.ofReal (K * ε ^ α) from rfl, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = K * m * (ε ^ α * ε ^ (-d)) := by ring
      _ ≤ K * m * ε ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK hm)
        rw [← Real.rpow_add hε, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hε hεle (by simpa [sub_eq_add_neg] using hd)
  have hglobalSum : ν (⋃ i, globalBad i) ≤ ENNReal.ofReal (K * C * ε ^ 2) := calc
    _ ≤ ∑' i, ν (globalBad i) := measure_iUnion_le _
    _ ≤ ∑' i, rate * profile i := ENNReal.tsum_le_tsum hglobal
    _ = rate * ∑' i, profile i := ENNReal.tsum_mul_left
    _ ≤ rate * ENNReal.ofReal (C * ε ^ (-(4 : ℝ))) := mul_le_mul_left' hprofile _
    _ ≤ _ := hscale hC (by linarith)
  have hperiodicSum : ν (⋃ j, periodicBad j) ≤ ENNReal.ofReal (K * D * ε ^ 2) := calc
    _ ≤ ∑' j, ν (periodicBad j) := measure_iUnion_le _
    _ ≤ ∑' _ : J, rate := ENNReal.tsum_le_tsum hperiodic
    _ = rate * (Fintype.card J : ℝ≥0∞) := by
      simp [tsum_fintype, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ rate * ENNReal.ofReal (D * ε ^ (-(12 : ℝ))) := mul_le_mul_left' hcount _
    _ ≤ _ := hscale hD (by linarith)
  calc
    _ ≤ ν (⋃ i, globalBad i) + ν (⋃ j, periodicBad j) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (K * C * ε ^ 2) + ENNReal.ofReal (K * D * ε ^ 2) :=
      add_le_add hglobalSum hperiodicSum
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- Absorb the potential cost of order `L` in Gaussian or stretched-exponential
decay of order `L ^ q`, for `q > 1`. -/
theorem eventual_absorb_linear_in_power {a c q : ℝ} (hc : 0 < c) (hq : 1 < q) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (a * L - c * L ^ q) ≤ Real.exp (-(c / 2) * L ^ q) := by
  have hforward : Tendsto (fun L : ℝ => L ^ (q - 1)) atTop atTop :=
    tendsto_rpow_atTop (sub_pos.mpr hq)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_atTop.1 hforward) (2 * a / c)] with L hL hlarge
  have hscaled : 2 * a ≤ L ^ (q - 1) * c := (div_le_iff₀ hc).mp hlarge
  have hpower : L ^ (q - 1) * L = L ^ q := by
    rw [← Real.rpow_add_one hL.ne', sub_add_cancel]
  have hscaled' := mul_le_mul_of_nonneg_right hscaled hL.le
  rw [mul_right_comm _ c L, hpower] at hscaled'
  apply Real.exp_le_exp.mpr
  linarith

/-- An inverse-cutoff exponential beats the weak-coupling normalization. -/
theorem tendsto_sqrt_abs_log_mul_exp_inv_power {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    Tendsto (fun ε : ℝ => Real.sqrt |Real.log ε| * Real.exp (-c * ε ^ (-q)))
      (𝓝[>] 0) (𝓝 0) := by
  have hlog : Tendsto (fun ε : ℝ => -Real.log ε) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hdecay : Tendsto (fun t : ℝ => Real.sqrt t * Real.exp (-(c * q) * t)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow, neg_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) (c * q) (mul_pos hc hq)
  refine squeeze_zero' (Eventually.of_forall fun ε =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) ?_ (hdecay.comp hlog)
  filter_upwards [self_mem_nhdsWithin, hlog.eventually_ge_atTop (0 : ℝ)] with ε hε hlogε
  have hpos : 0 < ε := hε
  have habs : |Real.log ε| = -Real.log ε := abs_of_nonpos (neg_nonneg.mp hlogε)
  have hpow : ε ^ (-q) = Real.exp (q * -Real.log ε) := by
    rw [Real.rpow_def_of_pos hpos]
    congr 1
    ring
  rw [habs, hpow]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.exp_le_exp.mpr
  have hlower : q * -Real.log ε ≤ Real.exp (q * -Real.log ε) := by
    have htwo := Real.two_mul_le_exp (x := q * -Real.log ε)
    have hnonneg := mul_nonneg hq.le hlogε
    linarith
  simpa only [neg_mul, mul_assoc, Function.comp_apply] using
    mul_le_mul_of_nonpos_left hlower (neg_nonpos.mpr hc.le)

/-- The normalized estimate retains both the Gaussian exit and winding error,
and the stretched-exponential exterior error. -/
theorem tendsto_normalized_fk_error (coupling : ℝ) {c p : ℝ} (hc : 0 < c) (hp : 1 < p) :
    Tendsto (fun ε : ℝ => (Real.sqrt |Real.log ε| / |coupling|) *
      (Real.exp (-c * ε ^ (-(4 : ℝ))) + Real.exp (-c * ε ^ (-(2 * p)))))
      (𝓝[>] 0) (𝓝 0) := by
  have h₁ := tendsto_sqrt_abs_log_mul_exp_inv_power hc (show (0 : ℝ) < 4 by norm_num)
  have h₂ := tendsto_sqrt_abs_log_mul_exp_inv_power hc (show 0 < 2 * p by linarith)
  convert (h₁.add h₂).const_mul (|coupling|⁻¹) using 1
  · ext ε
    simp only [Pi.add_apply, div_eq_mul_inv]
    ring
  · simp

/-- At period `ε⁻²`, the two centering errors `1 / |log ε|` and `L⁻⁸`
both vanish after division by the weak coupling scale. -/
theorem tendsto_normalized_center_error (coupling : ℝ) :
    Tendsto (fun ε : ℝ => (Real.sqrt |Real.log ε| / |coupling|) *
      (|Real.log ε|⁻¹ + ε ^ 16)) (𝓝[>] 0) (𝓝 0) := by
  have hlog : Tendsto (fun ε : ℝ => -Real.log ε) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have h₁ := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
  have h₂ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) 16 (by norm_num)
  have hsum := ((h₁.comp hlog).add (h₂.comp hlog)).const_mul (|coupling|⁻¹)
  simp only [add_zero, mul_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hlog.eventually_gt_atTop (0 : ℝ)] with ε hε hℓ
  have hpos : 0 < ε := hε
  have habs : |Real.log ε| = -Real.log ε := abs_of_neg (neg_pos.mp hℓ)
  have hpow : Real.exp (-(16 : ℝ) * -Real.log ε) = ε ^ 16 := by
    rw [neg_mul_neg]
    exact (Real.exp_nat_mul (Real.log ε) 16).trans (by rw [Real.exp_log hpos])
  have hhalf : (-Real.log ε) ^ (1 / 2 : ℝ) * (-Real.log ε)⁻¹ =
      (-Real.log ε) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hℓ]
    congr 1
    norm_num
  simp only [Function.comp_apply, Pi.add_apply, habs, Real.sqrt_eq_rpow, hpow]
  rw [← hhalf]
  rw [div_eq_mul_inv ((-Real.log ε) ^ (1 / 2 : ℝ))]
  ring

end PAM4D
