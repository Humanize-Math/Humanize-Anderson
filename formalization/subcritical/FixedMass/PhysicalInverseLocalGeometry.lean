import FixedMass.PhysicalInverseLocalTransfer
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Nested smooth periodic cutoffs for the local transfer. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def circleSquareSine : C(AddCircle (1 : ℝ), ℝ) :=
  ⟨fun z => (1 - (fourier 1 z).re) / 2,
    (continuous_const.sub (Complex.continuous_re.comp (fourier 1).continuous)).div_const 2⟩

private theorem circleSquareSine_coe (x : ℝ) :
    circleSquareSine (x : AddCircle (1 : ℝ)) = Real.sin (Real.pi * x) ^ 2 := by
  change (1 - (fourier 1 (x : AddCircle (1 : ℝ))).re) / 2 = _
  rw [fourier_coe_apply]
  have hArg : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ) =
      (((2 * (Real.pi * x) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hArg, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul',
    show Real.cos (Real.pi * x) ^ 2 = 1 - Real.sin (Real.pi * x) ^ 2 from
      eq_sub_of_add_eq (Real.cos_sq_add_sin_sq _)]
  ring

/-- Coordinate test for nested periodic cubes. In a centered lift this
is the square of the coordinate sine divided by the squared radius. -/
def unitCutoffGauge (z₀ : UnitTorus) (r : ℝ) (z : UnitTorus) (j : Fin 4) : ℝ :=
  circleSquareSine (z j - z₀ j) / r ^ 2

theorem unitCutoffGauge_projection (z₀ : UnitTorus) (r : ℝ) (x : Coordinates 4) (j : Fin 4) :
    unitCutoffGauge z₀ r (torusProjection4 1 x) j =
      Real.sin (Real.pi * (x j - torusRepresentative4 1 z₀ j)) ^ 2 / r ^ 2 := by
  have h := congrFun (torusProjection4_sub 1 x (torusRepresentative4 1 z₀)) j
  rw [torusProjection4_representative] at h
  change ((x j - torusRepresentative4 1 z₀ j : ℝ) : AddCircle (1 : ℝ)) =
    (torusProjection4 1 x) j - z₀ j at h
  change circleSquareSine ((torusProjection4 1 x) j - z₀ j) / r ^ 2 = _
  rw [← h]
  exact congrArg (· / r ^ 2) (circleSquareSine_coe (x j - torusRepresentative4 1 z₀ j))

theorem continuous_unitCutoffGauge (z₀ : UnitTorus) (r : ℝ) (j : Fin 4) :
    Continuous (fun z => unitCutoffGauge z₀ r z j) :=
  (circleSquareSine.continuous.comp ((continuous_apply j).sub continuous_const)).div_const _

/-- A closed periodic cube, expressed by its coordinate gauge. -/
def unitGaugeCube (z₀ : UnitTorus) (r A : ℝ) : Set UnitTorus :=
  {z | ∀ j, unitCutoffGauge z₀ r z j ≤ A}

theorem measurableSet_unitGaugeCube (z₀ : UnitTorus) (r A : ℝ) :
    MeasurableSet (unitGaugeCube z₀ r A) := by
  rw [show unitGaugeCube z₀ r A = ⋂ j : Fin 4, {z | unitCutoffGauge z₀ r z j ≤ A} by
    ext z
    simp [unitGaugeCube]]
  exact MeasurableSet.iInter fun j => measurableSet_le (continuous_unitCutoffGauge z₀ r j).measurable
    measurable_const

private theorem abs_sin_le_abs (s : ℝ) : |Real.sin s| ≤ |s| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.sin) (C := 1)
    (fun x _ => Real.differentiable_sin.differentiableAt)
    (fun x _ => by rw [Real.deriv_sin, Real.norm_eq_abs]; exact Real.abs_cos_le_one x)
    convex_univ (Set.mem_univ (0 : ℝ)) (Set.mem_univ s)
  simpa only [Real.sin_zero, sub_zero, one_mul, Real.norm_eq_abs] using h

theorem unitGaugeCube_contains_projected_cube (z₀ : UnitTorus) {r : ℝ} (hr : 0 < r)
    {c : ℝ} (_hc : 0 ≤ c) {x : Coordinates 4}
    (hx : ∀ j, |x j - torusRepresentative4 1 z₀ j| ≤ c * r) :
    torusProjection4 1 x ∈ unitGaugeCube z₀ r (Real.pi ^ 2 * c ^ 2) := by
  intro j
  rw [unitCutoffGauge_projection]
  apply (div_le_iff₀ (pow_pos hr 2)).2
  have h : |Real.sin (Real.pi * (x j - torusRepresentative4 1 z₀ j))| ≤ Real.pi * (c * r) :=
    (abs_sin_le_abs _).trans (by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      exact mul_le_mul_of_nonneg_left (hx j) Real.pi_pos.le)
  have hSq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hSq
  convert hSq using 1
  ring

private def unitCoordinateCutoff (z₀ : UnitTorus) (r a b : ℝ) (j : Fin 4) (x : UnitTorus) : ℝ :=
  Real.smoothTransition ((b - unitCutoffGauge z₀ r x j) / (b - a))

/-- Smooth periodic cutoff obtained by multiplying the four coordinate
transitions. The square-sine gauge avoids a discontinuity at the edge
of a choice of fundamental cell. -/
def unitCubeCutoff (z₀ : UnitTorus) (r a b : ℝ) : C(UnitTorus, ℂ) :=
  ⟨fun z => ((∏ j : Fin 4, unitCoordinateCutoff z₀ r a b j z : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (continuous_finset_prod _ fun j _ =>
      Real.smoothTransition.continuous.comp
        ((continuous_const.sub (continuous_unitCutoffGauge z₀ r j)).div_const (b - a)))⟩

theorem unitCubeCutoff_real (z₀ : UnitTorus) (r a b : ℝ) (x : UnitTorus) :
    conj (unitCubeCutoff z₀ r a b x) = unitCubeCutoff z₀ r a b x := Complex.conj_ofReal _

private theorem unitCubeCutoff_nonneg_le_one (z₀ : UnitTorus) (r a b : ℝ) (x : UnitTorus) :
    0 ≤ (∏ j : Fin 4, unitCoordinateCutoff z₀ r a b j x : ℝ) ∧
      (∏ j : Fin 4, unitCoordinateCutoff z₀ r a b j x : ℝ) ≤ 1 :=
  ⟨Finset.prod_nonneg (fun _ _ => Real.smoothTransition.nonneg _),
    Finset.prod_le_one (fun _ _ => Real.smoothTransition.nonneg _) (fun _ _ => Real.smoothTransition.le_one _)⟩

theorem unitCubeCutoff_one_of_mem (z₀ : UnitTorus) (r : ℝ) {a b : ℝ} (hab : a < b)
    {x : UnitTorus} (hx : x ∈ unitGaugeCube z₀ r a) : unitCubeCutoff z₀ r a b x = 1 := by
  change ((∏ j : Fin 4, unitCoordinateCutoff z₀ r a b j x : ℝ) : ℂ) = 1
  have h (j : Fin 4) : unitCoordinateCutoff z₀ r a b j x = 1 := by
    apply Real.smoothTransition.one_of_one_le
    exact (one_le_div (sub_pos.mpr hab)).2 (sub_le_sub_left (hx j) b)
  simp only [h, Finset.prod_const_one, Complex.ofReal_one]

theorem unitCubeCutoff_zero_of_ge (z₀ : UnitTorus) (r : ℝ) {a b : ℝ} (hab : a < b)
    {x : UnitTorus} {j : Fin 4} (hx : b ≤ unitCutoffGauge z₀ r x j) :
    unitCubeCutoff z₀ r a b x = 0 := by
  have h : unitCoordinateCutoff z₀ r a b j x = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hab.le))
  change ((∏ j : Fin 4, unitCoordinateCutoff z₀ r a b j x : ℝ) : ℂ) = 0
  rw [Finset.prod_eq_zero (Finset.mem_univ j) h, Complex.ofReal_zero]

theorem unitCubeCutoff_smooth (z₀ : UnitTorus) (r a b : ℝ) :
    ContDiff ℝ ∞ (fun x => unitCubeCutoff z₀ r a b (torusProjection4 1 x)) := by
  have h (j : Fin 4) : ContDiff ℝ ∞ (fun x => unitCoordinateCutoff z₀ r a b j (torusProjection4 1 x)) := by
    unfold unitCoordinateCutoff
    simp_rw [unitCutoffGauge_projection]
    have hS : ContDiff ℝ ∞ (fun x : Coordinates 4 => Real.sin (Real.pi * (x j - torusRepresentative4 1 z₀ j))) :=
      Real.contDiff_sin.comp (contDiff_const.mul ((contDiff_apply ℝ ℝ j).sub contDiff_const))
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub ((hS.pow 2).div_const _)).div_const _)
  exact Complex.ofRealCLM.contDiff.comp (contDiff_prod (t := Finset.univ) (fun j _ => h j))

private theorem smoothTransition_deriv_zero_of_outside {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition x = 0 := by
  have hx' : x < 0 ∨ 1 < x := by
    by_contra h
    push_neg at h
    exact hx ⟨h.1,h.2⟩
  rcases hx' with hl | hr
  · have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
      (show ∀ᶠ t in 𝓝 x, t < 0 from Iio_mem_nhds hl).mono fun _ hz =>
        Real.smoothTransition.zero_of_nonpos hz.le
    exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h).deriv
  · have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
      (show ∀ᶠ t in 𝓝 x, 1 < t from Ioi_mem_nhds hr).mono fun _ hz =>
        Real.smoothTransition.one_of_one_le hz.le
    exact ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq h).deriv

theorem smoothTransition_deriv_uniform_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |deriv Real.smoothTransition x| ≤ B := by
  have hCont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hCont.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (Real.norm_eq_abs _ ▸ hB x hx).trans (le_max_left _ _)
  · rw [smoothTransition_deriv_zero_of_outside hx, abs_zero]
    exact le_max_right _ _

private def realCoordinateCutoffProfile (r a b : ℝ) (s : ℝ) : ℝ :=
  Real.smoothTransition ((b - Real.sin (Real.pi * s) ^ 2 / r ^ 2) / (b - a))

private theorem unitCoordinateCutoff_projection (z₀ : UnitTorus) (r a b : ℝ) (j : Fin 4) (x : Coordinates 4) :
    unitCoordinateCutoff z₀ r a b j (torusProjection4 1 x) =
      realCoordinateCutoffProfile r a b (x j - torusRepresentative4 1 z₀ j) := by
  rw [unitCoordinateCutoff, unitCutoffGauge_projection, realCoordinateCutoffProfile]

private theorem realCoordinateCutoffProfile_hasDerivAt (r a b s : ℝ) :
    HasDerivAt (realCoordinateCutoffProfile r a b)
      ((deriv Real.smoothTransition ((b - Real.sin (Real.pi * s) ^ 2 / r ^ 2) / (b - a))) *
        (-(2 * Real.sin (Real.pi * s) * Real.cos (Real.pi * s) * Real.pi) / r ^ 2 / (b - a))) s := by
  have hSin := (Real.hasDerivAt_sin (Real.pi * s)).comp s ((hasDerivAt_id s).const_mul Real.pi)
  have hArg := (((hSin.pow 2).div_const (r ^ 2)).const_sub b).div_const (b - a)
  have hTrans := ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
    ((b - Real.sin (Real.pi * s) ^ 2 / r ^ 2) / (b - a))).hasDerivAt
  convert hTrans.comp s hArg using 1
  simp only [one_mul, Nat.cast_ofNat, pow_one, Function.comp_apply]
  ring

private theorem abs_deriv_realCoordinateCutoffProfile_le
    {r a b B : ℝ} (hr : 0 < r) (hab : a < b) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (hBound : ∀ x, |deriv Real.smoothTransition x| ≤ B) (s : ℝ) :
    |deriv (realCoordinateCutoffProfile r a b) s| ≤ (B * (2 * Real.pi * Real.sqrt b) / (b - a)) / r := by
  rw [(realCoordinateCutoffProfile_hasDerivAt r a b s).deriv]
  let u := (b - Real.sin (Real.pi * s) ^ 2 / r ^ 2) / (b - a)
  have hba := sub_pos.mpr hab
  change |deriv Real.smoothTransition u * _| ≤ _
  by_cases hu : u ∈ Icc (0 : ℝ) 1
  · have hSinSq : Real.sin (Real.pi * s) ^ 2 ≤ b * r ^ 2 := by
      apply (div_le_iff₀ (pow_pos hr 2)).1
      exact sub_nonneg.mp (by simpa only [zero_mul] using (le_div_iff₀ hba).1 hu.1)
    have hSin : |Real.sin (Real.pi * s)| ≤ Real.sqrt b * r := by
      have h := Real.sqrt_le_sqrt hSinSq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul hb, Real.sqrt_sq hr.le] at h
    rw [abs_mul, abs_div, abs_div, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg Real.pi_pos.le,
      abs_of_nonneg (sq_nonneg r), abs_of_pos (sub_pos.mpr hab)]
    have hNum :
        |(2 : ℝ)| * |Real.sin (Real.pi * s)| * |Real.cos (Real.pi * s)| * Real.pi ≤
          2 * (Real.sqrt b * r) * 1 * Real.pi := by
      rw [abs_of_nonneg zero_le_two]
      gcongr
      exact Real.abs_cos_le_one _
    calc
      _ ≤ B * (2 * (Real.sqrt b * r) * 1 * Real.pi / r ^ 2 / (b - a)) :=
        mul_le_mul (hBound u)
          (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hNum (sq_nonneg r)) (sub_nonneg.mpr hab.le))
          (by positivity) hB
      _ = _ := by
        field_simp [hr.ne', (sub_pos.mpr hab).ne']
        ring
  · rw [smoothTransition_deriv_zero_of_outside hu, zero_mul, abs_zero]
    positivity

/-- Cutoff derivatives are uniformly controlled after scaling by the
radius, because the transition only sees coordinates of order r. -/
theorem norm_unitCubeCutoff_jet_le
    (z₀ : UnitTorus) {r a b B : ℝ} (hr : 0 < r) (hab : a < b) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (hBound : ∀ x, |deriv Real.smoothTransition x| ≤ B) (j : Fin 4) (x : UnitTorus) :
    ‖unitCutoffJet (unitCubeCutoff z₀ r a b) j 1 x‖ ≤ (B * (2 * Real.pi * Real.sqrt b) / (b - a)) / r := by
  let F := unitCubeCutoff z₀ r a b
  let d : Coordinates 4 := Pi.single j (1 : ℝ)
  let z := torusRepresentative4 1 x
  let s := z j - torusRepresentative4 1 z₀ j
  let P := realCoordinateCutoffProfile r a b
  let C := ∏ k ∈ Finset.univ.erase j, P (z k - torusRepresentative4 1 z₀ k)
  have hC : 0 ≤ C ∧ C ≤ 1 :=
    ⟨Finset.prod_nonneg (fun _ _ => Real.smoothTransition.nonneg _),
      Finset.prod_le_one (fun _ _ => Real.smoothTransition.nonneg _) (fun _ _ => Real.smoothTransition.le_one _)⟩
  have hFun : (fun t : ℝ => F (torusProjection4 1 (z + t • d))) =
      fun t => ((P (s + t) * C : ℝ) : ℂ) := by
    funext t
    change ((∏ k : Fin 4, unitCoordinateCutoff z₀ r a b k (torusProjection4 1 (z + t • d)) : ℝ) : ℂ) = _
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), unitCoordinateCutoff_projection]
    have hJ : (z + t • d) j - torusRepresentative4 1 z₀ j = s + t := by
      simp only [s, d, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      ring
    rw [hJ]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    rw [unitCoordinateCutoff_projection]
    have hK := (Finset.mem_erase.mp hk).1
    simp only [d, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hK, smul_zero, add_zero]
    rfl
  have hFromJet : HasDerivAt (fun t : ℝ => F (torusProjection4 1 (z + t • d)))
      (unitCutoffJet F j 1 x) 0 := by
    simpa only [F, d, z, unitCutoffJet, smoothDirectionalJet, zero_smul, add_zero] using
      smoothDirectionalJet_hasDerivAt d z (unitCubeCutoff_smooth z₀ r a b) 0 (0 : ℝ)
  have hFromLine : HasDerivAt (fun t : ℝ => ((P (s + t) * C : ℝ) : ℂ))
      ((deriv P s * C : ℝ) : ℂ) 0 := by
    have hD : HasDerivAt P (deriv P s) s := by
      rw [(realCoordinateCutoffProfile_hasDerivAt r a b s).deriv]
      exact realCoordinateCutoffProfile_hasDerivAt r a b s
    have hD₀ : HasDerivAt P (deriv P s) (s + id (0 : ℝ)) := by
      simpa only [id_eq, add_zero] using hD
    have hP := (hD₀.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add s)).mul_const C
    simpa only [add_zero, mul_one, Function.comp_apply] using hP.ofReal_comp
  rw [hFun] at hFromJet
  rw [show unitCubeCutoff z₀ r a b = F from rfl, hFromJet.unique hFromLine,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hC.2).trans
    (abs_deriv_realCoordinateCutoffProfile_le hr hab hb hB hBound s)

private theorem continuous_torusProjection4_unit : Continuous (torusProjection4 1) := by
  apply continuous_pi
  intro j
  exact (AddCircle.continuous_mk' 1).comp (continuous_apply j)

private theorem unitCutoffJet_succ_eq_zero_of_eventually_constant
    (F : C(UnitTorus, ℂ)) (j : Fin 4) (n : ℕ) (x : UnitTorus) (c : ℂ)
    (h : (fun y : Coordinates 4 => F (torusProjection4 1 y)) =ᶠ[𝓝 (torusRepresentative4 1 x)] fun _ => c) :
    unitCutoffJet F j (n + 1) x = 0 := by
  let z := torusRepresentative4 1 x
  let d : Coordinates 4 := Pi.single j (1 : ℝ)
  let f : Coordinates 4 → ℂ := fun y => F (torusProjection4 1 y)
  let g : Coordinates 4 → ℂ := fun _ => c
  have hJet (k : ℕ) : smoothDirectionalJet d f k =ᶠ[𝓝 z] smoothDirectionalJet d g k := by
    induction k with
    | zero => exact h
    | succ k ih =>
      exact (ih.fderiv (𝕜 := ℝ)).mono fun _ hy => congrArg (fun T : Coordinates 4 →L[ℝ] ℂ => T d) hy
  have hConst (k : ℕ) : smoothDirectionalJet d g (k + 1) = fun _ => 0 := by
    induction k with
    | zero => simp [smoothDirectionalJet, g]
    | succ k ih =>
      change (fun y => fderiv ℝ (smoothDirectionalJet d g (k + 1)) y d) = _
      rw [ih]
      simp
  have hEq := (hJet (n + 1)).eq_of_nhds
  rw [hConst n] at hEq
  exact hEq

theorem unitCubeCutoff_jet_zero_of_lt (z₀ : UnitTorus) (r : ℝ) {a b : ℝ} (hab : a < b)
    (j : Fin 4) (n : ℕ) (x : UnitTorus) (hx : ∀ k, unitCutoffGauge z₀ r x k < a) :
    unitCutoffJet (unitCubeCutoff z₀ r a b) j (n + 1) x = 0 := by
  apply unitCutoffJet_succ_eq_zero_of_eventually_constant _ _ _ _ (1 : ℂ)
  have h (k : Fin 4) : ∀ᶠ y in 𝓝 (torusRepresentative4 1 x),
      unitCutoffGauge z₀ r (torusProjection4 1 y) k < a := by
    have hX : unitCutoffGauge z₀ r (torusProjection4 1 (torusRepresentative4 1 x)) k < a := by
      simpa only [torusProjection4_representative] using hx k
    exact ((continuous_unitCutoffGauge z₀ r k).comp continuous_torusProjection4_unit).continuousAt.eventually_lt
      continuousAt_const hX
  filter_upwards [eventually_all.2 h] with y hy
  exact unitCubeCutoff_one_of_mem z₀ r hab fun k => (hy k).le

theorem unitCubeCutoff_jet_zero_of_gt (z₀ : UnitTorus) (r : ℝ) {a b : ℝ} (hab : a < b)
    (j k : Fin 4) (n : ℕ) (x : UnitTorus) (hx : b < unitCutoffGauge z₀ r x k) :
    unitCutoffJet (unitCubeCutoff z₀ r a b) j (n + 1) x = 0 := by
  apply unitCutoffJet_succ_eq_zero_of_eventually_constant _ _ _ _ (0 : ℂ)
  have h : ∀ᶠ y in 𝓝 (torusRepresentative4 1 x),
      b < unitCutoffGauge z₀ r (torusProjection4 1 y) k := by
    have hX : b < unitCutoffGauge z₀ r (torusProjection4 1 (torusRepresentative4 1 x)) k := by
      simpa only [torusProjection4_representative] using hx
    exact continuousAt_const.eventually_lt
      ((continuous_unitCutoffGauge z₀ r k).comp continuous_torusProjection4_unit).continuousAt hX
  filter_upwards [h] with y hy
  exact unitCubeCutoff_zero_of_ge z₀ r hab hy.le

theorem unitCutoffJet_one_sub (F : C(UnitTorus, ℂ)) (j : Fin 4) (n : ℕ) (x : UnitTorus) :
    unitCutoffJet (1 - F) j (n + 1) x = -unitCutoffJet F j (n + 1) x := by
  let d : Coordinates 4 := Pi.single j (1 : ℝ)
  let f : Coordinates 4 → ℂ := fun y => F (torusProjection4 1 y)
  have h (n : ℕ) :
      smoothDirectionalJet d (fun y => 1 - f y) (n + 1) =
        fun y => -smoothDirectionalJet d f (n + 1) y := by
    induction n with
    | zero =>
      funext y
      change fderiv ℝ (fun y => 1 - f y) y d = -(fderiv ℝ f y d)
      rw [fderiv_const_sub]
      rfl
    | succ n ih =>
      funext y
      change fderiv ℝ (smoothDirectionalJet d (fun z => 1 - f z) (n + 1)) y d =
        -(fderiv ℝ (smoothDirectionalJet d f (n + 1)) y d)
      rw [ih, fderiv_neg]
      rfl
  exact congrFun (h n) (torusRepresentative4 1 x)

theorem unitCutoffJet_product (F H : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x => F (torusProjection4 1 x)))
    (hH : ContDiff ℝ ∞ (fun x => H (torusProjection4 1 x))) (j : Fin 4) (x : UnitTorus) :
    unitCutoffJet (F * H) j 1 x = F x * unitCutoffJet H j 1 x + H x * unitCutoffJet F j 1 x := by
  let d : Coordinates 4 := Pi.single j (1 : ℝ)
  let z := torusRepresentative4 1 x
  change fderiv ℝ (fun y => F (torusProjection4 1 y) * H (torusProjection4 1 y)) z d = _
  rw [fderiv_mul (hF.differentiable (by simp) z) (hH.differentiable (by simp) z)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, z,
    torusProjection4_representative]
  rfl

theorem unitCubeCutoff_norm_le_one (z₀ : UnitTorus) (r a b : ℝ) (x : UnitTorus) :
    ‖unitCubeCutoff z₀ r a b x‖ ≤ 1 := by
  change ‖((∏ j : Fin 4, unitCoordinateCutoff z₀ r a b j x : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg (unitCubeCutoff_nonneg_le_one z₀ r a b x).1]
  exact (unitCubeCutoff_nonneg_le_one z₀ r a b x).2

theorem unitCubeCutoff_defect_norm_le_one (z₀ : UnitTorus) (r a b : ℝ) (x : UnitTorus) :
    ‖1 - unitCubeCutoff z₀ r a b x‖ ≤ 1 := by
  change ‖(1 : ℂ) - ((∏ j : Fin 4, unitCoordinateCutoff z₀ r a b j x : ℝ) : ℂ)‖ ≤ 1
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (unitCubeCutoff_nonneg_le_one z₀ r a b x).2)]
  exact sub_le_self _ (unitCubeCutoff_nonneg_le_one z₀ r a b x).1

set_option maxHeartbeats 1500000 in
/-- The nested periodic cutoffs have constants independent of radius.
The continuous damping function is allowed to be any cutoff that is one
on the enlarged cube and zero outside the region of observation. -/
theorem exists_localTransferGeometry_unitGaugeCube_uniform {a : ℝ} (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (z₀ : UnitTorus) {r : ℝ}, 0 < r → ∀ (E : Set UnitTorus), MeasurableSet E →
        ∀ d : C(UnitTorus, ℝ), (∀ x, d x ≤ 1) → (∀ x ∉ E, d x = 0) →
        (∀ x ∈ unitGaugeCube z₀ r (7 * a), d x = 1) →
        ∃ G : LocalTransferGeometry r K, G.region = E ∧ G.d = d ∧
          ∀ x ∈ unitGaugeCube z₀ r a, G.χ x = 0 ∧ G.θ x = 0 := by
  classical
  obtain ⟨B,hB,hDeriv⟩ := smoothTransition_deriv_uniform_bound
  let M := B * (2 * Real.pi * Real.sqrt (7 * a)) / a
  let K := 2 * M
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hK : 0 ≤ K := mul_nonneg zero_le_two hM
  refine ⟨K,hK,?_⟩
  intro z₀ r hr E hE d hd₁ hdOff hdOne
  let U := unitCubeCutoff z₀ r a (2 * a)
  let W := unitCubeCutoff z₀ r (3 * a) (4 * a)
  let T := unitCubeCutoff z₀ r (5 * a) (6 * a)
  let ζ := unitCubeCutoff z₀ r (6 * a) (7 * a)
  let χ : C(UnitTorus, ℂ) := 1 - W
  let θ : C(UnitTorus, ℂ) := T * (1 - U)
  have hU := unitCubeCutoff_smooth z₀ r a (2 * a)
  have hW := unitCubeCutoff_smooth z₀ r (3 * a) (4 * a)
  have hT := unitCubeCutoff_smooth z₀ r (5 * a) (6 * a)
  have hζ := unitCubeCutoff_smooth z₀ r (6 * a) (7 * a)
  have hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x)) := contDiff_const.sub hW
  have hθ : ContDiff ℝ ∞ (fun x => θ (torusProjection4 1 x)) := hT.mul (contDiff_const.sub hU)
  have hUW : a < 2 * a := by linarith only [ha]
  have hWW : 3 * a < 4 * a := by linarith only [ha]
  have hTW : 5 * a < 6 * a := by linarith only [ha]
  have hζW : 6 * a < 7 * a := by linarith only [ha]
  have hNormχ (x : UnitTorus) : ‖χ x‖ ≤ 1 := unitCubeCutoff_defect_norm_le_one z₀ r (3 * a) (4 * a) x
  have hNormζ := unitCubeCutoff_norm_le_one z₀ r (6 * a) (7 * a)
  have hNormT := unitCubeCutoff_norm_le_one z₀ r (5 * a) (6 * a)
  have hNormU := unitCubeCutoff_defect_norm_le_one z₀ r a (2 * a)
  have hNormθ (x : UnitTorus) : ‖θ x‖ ≤ 1 := by
    change ‖T x * (1 - U x)‖ ≤ _
    rw [norm_mul]
    exact mul_le_one₀ (hNormT x) (norm_nonneg _) (hNormU x)
  have hInside (x : UnitTorus) :
      x ∈ unitGaugeCube z₀ r (7 * a) ∨ ∃ k, 7 * a < unitCutoffGauge z₀ r x k := by
    by_cases h : x ∈ unitGaugeCube z₀ r (7 * a)
    · exact Or.inl h
    right
    change ¬ ∀ k, unitCutoffGauge z₀ r x k ≤ 7 * a at h
    push_neg at h
    exact h
  have hConstant {a₁ a₂ : ℝ} (hDiff : a₂ - a₁ = a) (hb : 0 ≤ a₂) (hTop : a₂ ≤ 7 * a)
      (j : Fin 4) (x : UnitTorus) :
      ‖unitCutoffJet (unitCubeCutoff z₀ r a₁ a₂) j 1 x‖ ≤ M / r := by
    have hab : a₁ < a₂ := sub_pos.mp (by rwa [hDiff])
    refine (norm_unitCubeCutoff_jet_le z₀ hr hab hb hB hDeriv j x).trans ?_
    rw [hDiff]
    dsimp only [M]
    gcongr
  have hDerivU := hConstant (show 2 * a - a = a by ring) (by positivity) (show 2 * a ≤ 7 * a by linarith only [ha])
  have hDerivW := hConstant (show 4 * a - 3 * a = a by ring) (by positivity) (show 4 * a ≤ 7 * a by linarith only [ha])
  have hDerivT := hConstant (show 6 * a - 5 * a = a by ring) (by positivity) (show 6 * a ≤ 7 * a by linarith only [ha])
  have hDerivζ := hConstant (show 7 * a - 6 * a = a by ring) (by positivity) (show 7 * a ≤ 7 * a by rfl)
  have hScale : M / r ≤ K / r :=
    div_le_div_of_nonneg_right (by dsimp only [K]; linarith only [hM]) hr.le
  have hDerivχ (j : Fin 4) (x : UnitTorus) : ‖unitCutoffJet χ j 1 x‖ ≤ K / r := by
    rw [show unitCutoffJet χ j 1 x = -unitCutoffJet W j 1 x from
      unitCutoffJet_one_sub W j 0 x, norm_neg]
    exact (hDerivW j x).trans hScale
  have hθProduct (j : Fin 4) (x : UnitTorus) :
      unitCutoffJet θ j 1 x = T x * (-unitCutoffJet U j 1 x) + (1 - U x) * unitCutoffJet T j 1 x := by
    have h := unitCutoffJet_product T (1 - U) hT (contDiff_const.sub hU) j x
    rw [show unitCutoffJet (1 - U) j 1 x = -unitCutoffJet U j 1 x from unitCutoffJet_one_sub U j 0 x] at h
    exact h
  have hDerivθ (j : Fin 4) (x : UnitTorus) : ‖unitCutoffJet θ j 1 x‖ ≤ K / r := by
    rw [hθProduct]
    calc
      _ ≤ ‖T x * (-unitCutoffJet U j 1 x)‖ + ‖(1 - U x) * unitCutoffJet T j 1 x‖ := norm_add_le _ _
      _ ≤ M / r + M / r := by
        rw [norm_mul, norm_mul, norm_neg]
        exact add_le_add
          ((mul_le_of_le_one_left (norm_nonneg _) (hNormT x)).trans (hDerivU j x))
          ((mul_le_of_le_one_left (norm_nonneg _) (hNormU x)).trans (hDerivT j x))
      _ = _ := by dsimp only [K]; ring
  have hAnn (j : Fin 4) (x : UnitTorus)
      (hNonzero : unitCutoffJet χ j 1 x ≠ 0 ∨ unitCutoffJet χ j 2 x ≠ 0) :
      (∀ k, unitCutoffGauge z₀ r x k ≤ 4 * a) ∧ ∃ k, 3 * a ≤ unitCutoffGauge z₀ r x k := by
    have hFirst : unitCutoffJet χ j 1 x = -unitCutoffJet W j 1 x := unitCutoffJet_one_sub W j 0 x
    have hSecond : unitCutoffJet χ j 2 x = -unitCutoffJet W j 2 x := unitCutoffJet_one_sub W j 1 x
    constructor
    · intro k
      by_contra! h
      rw [hFirst, hSecond, unitCubeCutoff_jet_zero_of_gt z₀ r hWW j k 0 x h,
        unitCubeCutoff_jet_zero_of_gt z₀ r hWW j k 1 x h, neg_zero] at hNonzero
      exact hNonzero.elim (fun h => h rfl) (fun h => h rfl)
    · by_contra! h
      rw [hFirst, hSecond, unitCubeCutoff_jet_zero_of_lt z₀ r hWW j 0 x h,
        unitCubeCutoff_jet_zero_of_lt z₀ r hWW j 1 x h, neg_zero] at hNonzero
      exact hNonzero.elim (fun h => h rfl) (fun h => h rfl)
  let G : LocalTransferGeometry r K :=
    { region := E, region_measurable := hE, d := d, d_le_one := hd₁, d_off := hdOff
      χ := χ, ζ := ζ, θ := θ, χ_smooth := hχ, ζ_smooth := hζ, θ_smooth := hθ
      χ_real := fun x => by
        change conj (1 - W x) = 1 - W x
        rw [map_sub, map_one, unitCubeCutoff_real]
      ζ_real := unitCubeCutoff_real z₀ r (6 * a) (7 * a)
      θ_real := fun x => by
        change conj (T x * (1 - U x)) = T x * (1 - U x)
        rw [map_mul, map_sub, map_one, unitCubeCutoff_real, unitCubeCutoff_real]
      χ_le_one := hNormχ
      χ_defect := fun x => by
        change ‖1 - W x - 1‖ ≤ _
        rw [show (1 : ℂ) - W x - 1 = -W x by ring, norm_neg]
        rcases hInside x with hx | ⟨k,hk⟩
        · rw [hdOne x hx, Real.sqrt_one]
          exact unitCubeCutoff_norm_le_one z₀ r (3 * a) (4 * a) x
        · rw [show W x = 0 from unitCubeCutoff_zero_of_ge z₀ r hWW (j := k) (by linarith only [ha,hk]), norm_zero]
          exact Real.sqrt_nonneg _
      ζ_weight := fun x => by
        rcases hInside x with hx | ⟨k,hk⟩
        · rw [hdOne x hx, Real.sqrt_one]
          exact hNormζ x
        · rw [show ζ x = 0 from unitCubeCutoff_zero_of_ge z₀ r hζW hk.le, norm_zero]
          exact Real.sqrt_nonneg _
      θ_weight := fun x => by
        rcases hInside x with hx | ⟨k,hk⟩
        · rw [hdOne x hx, Real.sqrt_one]
          exact hNormθ x
        · change ‖T x * (1 - U x)‖ ≤ _
          rw [show T x = 0 from unitCubeCutoff_zero_of_ge z₀ r hTW (j := k) (by linarith only [ha,hk]),
            zero_mul, norm_zero]
          exact Real.sqrt_nonneg _
      χ_derivative := hDerivχ
      ζ_derivative := fun j x => by
        rcases hInside x with hx | ⟨k,hk⟩
        · rw [hdOne x hx, Real.sqrt_one, mul_one]
          exact (hDerivζ j x).trans hScale
        · rw [show unitCutoffJet ζ j 1 x = 0 from unitCubeCutoff_jet_zero_of_gt z₀ r hζW j k 0 x hk,
            norm_zero]
          exact mul_nonneg (div_nonneg hK hr.le) (Real.sqrt_nonneg _)
      θ_derivative := fun j x => by
        rcases hInside x with hx | ⟨k,hk⟩
        · rw [hdOne x hx, Real.sqrt_one, mul_one]
          exact hDerivθ j x
        · have hk' : 6 * a < unitCutoffGauge z₀ r x k := by linarith only [ha,hk]
          rw [hθProduct, show T x = 0 from unitCubeCutoff_zero_of_ge z₀ r hTW hk'.le,
            show unitCutoffJet T j 1 x = 0 from unitCubeCutoff_jet_zero_of_gt z₀ r hTW j k 0 x hk',
            zero_mul, mul_zero, add_zero, norm_zero]
          exact mul_nonneg (div_nonneg hK hr.le) (Real.sqrt_nonneg _)
      source_plateau := fun x hx => by
        apply unitCubeCutoff_one_of_mem z₀ r hζW
        intro k
        by_contra! hk
        have h0 : W x = 0 := unitCubeCutoff_zero_of_ge z₀ r hWW (j := k) (by linarith only [ha,hk])
        exact hx (show χ x = 1 by change 1 - W x = 1; rw [h0, sub_zero])
      annular_plateau := fun j x hx => by
        obtain ⟨hUpper, k, hk⟩ := hAnn j x hx
        have hOuter : T x = 1 := unitCubeCutoff_one_of_mem z₀ r hTW
          (fun i => by have h := hUpper i; linarith only [h,ha])
        have hInner : U x = 0 := unitCubeCutoff_zero_of_ge z₀ r hUW (j := k) (by linarith only [ha,hk])
        refine ⟨unitCubeCutoff_one_of_mem z₀ r hζW (fun i => by have h := hUpper i; linarith only [h,ha]), ?_, ?_⟩
        · change T x * (1 - U x) = 1
          rw [hOuter, hInner, sub_zero, mul_one]
        · rw [hθProduct,
            show unitCutoffJet U j 1 x = 0 from unitCubeCutoff_jet_zero_of_gt z₀ r hUW j k 0 x
              (by linarith only [ha,hk]),
            show unitCutoffJet T j 1 x = 0 from unitCubeCutoff_jet_zero_of_lt z₀ r hTW j 0 x
              (fun i => by have h := hUpper i; linarith only [h,ha]),
            neg_zero, mul_zero, mul_zero, add_zero] }
  refine ⟨G, rfl, rfl, fun x hx => ⟨?_, ?_⟩⟩
  · have h1 : W x = 1 := unitCubeCutoff_one_of_mem z₀ r hWW fun i =>
      (hx i).trans (by linarith only [ha])
    change 1 - W x = 0
    rw [h1, sub_self]
  · have h1 : U x = 1 := unitCubeCutoff_one_of_mem z₀ r hUW hx
    change T x * (1 - U x) = 0
    rw [h1, sub_self, mul_zero]

/-- The local transfer geometry specialized to a fixed centre. -/
theorem exists_localTransferGeometry_unitGaugeCube (z₀ : UnitTorus) {a : ℝ} (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {r : ℝ}, 0 < r → ∀ (E : Set UnitTorus), MeasurableSet E →
        ∀ d : C(UnitTorus, ℝ), (∀ x, d x ≤ 1) → (∀ x ∉ E, d x = 0) →
        (∀ x ∈ unitGaugeCube z₀ r (7 * a), d x = 1) →
        ∃ G : LocalTransferGeometry r K, G.region = E ∧ G.d = d ∧
          ∀ x ∈ unitGaugeCube z₀ r a, G.χ x = 0 ∧ G.θ x = 0 := by
  obtain ⟨K,hK,h⟩ := exists_localTransferGeometry_unitGaugeCube_uniform ha
  exact ⟨K,hK,@h z₀⟩

/-- A standard choice of the whole local geometry, including the damping
cutoff itself. -/
theorem exists_standardLocalTransferGeometry (z₀ : UnitTorus) {a : ℝ} (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {r : ℝ}, 0 < r →
      ∃ G : LocalTransferGeometry r K, G.region = unitGaugeCube z₀ r (8 * a) ∧
        ∀ x ∈ unitGaugeCube z₀ r a, G.χ x = 0 ∧ G.θ x = 0 := by
  obtain ⟨K,hK,hExists⟩ := exists_localTransferGeometry_unitGaugeCube z₀ ha
  refine ⟨K,hK,?_⟩
  intro r hr
  let c := unitCubeCutoff z₀ r (7 * a) (8 * a)
  let d : C(UnitTorus, ℝ) := ⟨fun x => (c x).re, Complex.continuous_re.comp c.continuous⟩
  let E := unitGaugeCube z₀ r (8 * a)
  have hE : MeasurableSet E := measurableSet_unitGaugeCube z₀ r (8 * a)
  have hab : 7 * a < 8 * a := by linarith only [ha]
  have hd₁ (x : UnitTorus) : d x ≤ 1 :=
    (Complex.re_le_norm _).trans (unitCubeCutoff_norm_le_one z₀ r (7 * a) (8 * a) x)
  have hdOff (x : UnitTorus) (hx : x ∉ E) : d x = 0 := by
    change ¬ ∀ k, unitCutoffGauge z₀ r x k ≤ 8 * a at hx
    push_neg at hx
    obtain ⟨k,hk⟩ := hx
    change (c x).re = 0
    rw [show c x = 0 from unitCubeCutoff_zero_of_ge z₀ r hab hk.le, Complex.zero_re]
  have hdOne (x : UnitTorus) (hx : x ∈ unitGaugeCube z₀ r (7 * a)) : d x = 1 := by
    change (c x).re = 1
    rw [show c x = 1 from unitCubeCutoff_one_of_mem z₀ r hab hx, Complex.one_re]
  obtain ⟨G,hG,_,hZero⟩ := hExists hr E hE d hd₁ hdOff hdOne
  exact ⟨G,hG,hZero⟩

/-- Agreement of bounded multiplication potentials off the affected
cube implies the operator agreements required for the local transfer. -/
theorem boundedTorusMultiplications_agree_on_cutoff {a a' : UnitTorus → ℂ} {M M' : ℝ}
    (ha : AEStronglyMeasurable a (volume : Measure UnitTorus))
    (hBound : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖a x‖ ≤ M)
    (ha' : AEStronglyMeasurable a' (volume : Measure UnitTorus))
    (hBound' : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖a' x‖ ≤ M')
    {E : Set UnitTorus} (hAgree : ∀ᵐ x ∂(volume : Measure UnitTorus), x ∉ E → a' x = a x)
    (χ : C(UnitTorus, ℂ)) (hχ : ∀ x ∈ E, χ x = 0) (f : UnitTorusL2) :
    boundedTorusMultiplication ha' hBound' (torusMultiplication χ f) =
      boundedTorusMultiplication ha hBound (torusMultiplication χ f) := by
  apply Lp.ext
  filter_upwards [boundedTorusMultiplication_coe ha' hBound' (torusMultiplication χ f),
    boundedTorusMultiplication_coe ha hBound (torusMultiplication χ f),
    torusMultiplication_coe χ f, hAgree] with x h₁ h₂ h₃ h
  rw [h₁, h₂, h₃]
  by_cases hx : x ∈ E
  · rw [hχ x hx, zero_mul, mul_zero, mul_zero]
  · rw [h hx]

end FixedMass
