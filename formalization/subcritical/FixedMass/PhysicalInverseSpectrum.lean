import FixedMass.PhysicalInverseCompact
import FixedMass.MassShift
import PAM4D.TorusNumericalPositivity
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Conditional poles for the unit-torus resolvent

Injective compact perturbations of the identity have closed range. For
the physical factor the range is also dense, using the symmetry of the
real multiplication operator and the free Green map.
-/

open Filter Function MeasureTheory PAM4D Set Submodule
open scoped ComplexConjugate ContinuousMap ENNReal InnerProductSpace NNReal Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Injectivity of a compact perturbation of the identity gives a uniform lower bound. -/
theorem identity_add_compact_antilipschitz {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (K : H →L[ℂ] H) (hK : IsCompactOperator K)
    (hInj : Injective ((1 : H →L[ℂ] H) + K)) :
    ∃ c : ℝ≥0, AntilipschitzWith c ((1 : H →L[ℂ] H) + K) := by
  classical
  let B : H →L[ℂ] H := 1 + K
  have hKapply (x : H) : B x - K x = x := by simp [B]
  have hLo : ∃ c : ℝ, 0 < c ∧ ∀ x : H, ‖x‖ = 1 → c ≤ ‖B x‖ := by
    by_contra! h
    have hChoose (n : ℕ) : ∃ x : H, ‖x‖ = 1 ∧ ‖B x‖ < ((n : ℝ) + 1)⁻¹ :=
      h _ (by positivity)
    choose x hNorm hSmall using hChoose
    have hBzero : Tendsto (fun n => B (x n)) atTop (𝓝 0) := by
      have hCast : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
        apply tendsto_atTop.2
        intro r
        exact (tendsto_atTop.1 (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop) r).mono
          fun n hn => hn.trans (le_add_of_nonneg_right (by norm_num))
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hSmall n).le)
        (tendsto_inv_atTop_zero.comp hCast)
    obtain ⟨S, hS, hRange⟩ := hK.image_closedBall_subset_compact 1
    have hKx (n : ℕ) : K (x n) ∈ S := hRange ⟨x n, by simp [Metric.mem_closedBall, hNorm n], rfl⟩
    obtain ⟨z, _, subseq, hMono, hSublim⟩ := hS.tendsto_subseq hKx
    have hBzero' : Tendsto (fun n => B (x (subseq n))) atTop (𝓝 0) :=
      hBzero.comp hMono.tendsto_atTop
    have hxlim : Tendsto (fun n => x (subseq n)) atTop (𝓝 (-z)) := by
      simpa only [Function.comp_apply, hKapply, zero_sub] using hBzero'.sub hSublim
    have hNormLimit : ‖(-z : H)‖ = 1 := by
      have hConst : Tendsto (fun n => ‖x (subseq n)‖) atTop (𝓝 1) := by
        simpa only [hNorm] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
      exact tendsto_nhds_unique ((continuous_norm.tendsto (-z)).comp hxlim) hConst
    have hBlim : B (-z) = 0 :=
      tendsto_nhds_unique (B.continuous.continuousAt.tendsto.comp hxlim) hBzero'
    have hz : -z = 0 := hInj (hBlim.trans B.map_zero.symm)
    rw [hz, norm_zero] at hNormLimit
    exact zero_ne_one hNormLimit
  obtain ⟨c, hc, hUnit⟩ := hLo
  refine ⟨⟨c⁻¹, inv_nonneg.mpr hc.le⟩, antilipschitzWith_iff_le_mul_dist.mpr ?_⟩
  intro x y
  change dist x y ≤ c⁻¹ * dist (B x) (B y)
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  let u := x - y
  change ‖u‖ ≤ c⁻¹ * ‖B u‖
  by_cases hu : u = 0
  · simp [hu]
  have huPos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hScale : ‖(((‖u‖)⁻¹ : ℝ) : ℂ) • u‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ huPos.ne']
  have h := hUnit _ hScale
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] at h
  exact (le_inv_mul_iff₀ hc).2 (by simpa only [mul_comm] using (le_inv_mul_iff₀ huPos).1 h)

/-- Dense range follows from the kernel of the reversed factor associated
with the adjoint, using injectivity and the symmetry of the compact Green map. -/
theorem isUnit_one_add_compactFactor {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G V V' : H →L[ℂ] H) (hCompG : IsCompactOperator G)
    (hG : ∀ x y, ⟪G x,y⟫_ℂ = ⟪x,G y⟫_ℂ)
    (hV : ∀ x y, ⟪V x,y⟫_ℂ = ⟪x,V' y⟫_ℂ)
    (hInj : Injective (1 + V * G : H →L[ℂ] H))
    (hInj' : Injective (1 + V' * G : H →L[ℂ] H)) :
    IsUnit (1 + V * G : H →L[ℂ] H) := by
  let B : H →L[ℂ] H := 1 + V * G
  let B' : H →L[ℂ] H := 1 + V' * G
  have hComp : IsCompactOperator (V * G) := hCompG.clm_comp V
  have hAnt := identity_add_compact_antilipschitz (V * G) hComp hInj
  have hOrth : (LinearMap.range B.toLinearMap)ᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).2
    intro x hx
    have hB (y : H) : ⟪B y,x⟫_ℂ = 0 := hx (B y) ⟨y,rfl⟩
    have hY (y : H) : ⟪y,x + G (V' x)⟫_ℂ = 0 := by
      rw [inner_add_right, ← hG, ← hV, ← inner_add_left]
      exact hB y
    have hz : x + G (V' x) = 0 := inner_self_eq_zero.1 (hY _)
    have hxG : G (-(V' x)) = x := by
      rw [map_neg, eq_comm, ← add_eq_zero_iff_eq_neg]
      exact hz
    have hBx : B' (-(V' x)) = 0 := by
      change -(V' x) + V' (G (-(V' x))) = 0
      rw [hxG, neg_add_cancel]
    have hVx : -(V' x) = 0 := hInj' (hBx.trans B'.map_zero.symm)
    rw [hVx, map_zero] at hxG
    exact hxG.symm
  have hDense : (LinearMap.range B.toLinearMap).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hOrth, Submodule.bot_orthogonal_eq_top]
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ((B.bijective_iff_dense_range_and_antilipschitz).mpr ⟨hDense,hAnt⟩)

theorem fixedMassPerturbation_inner_symmetric (strength ε counterterm : ℝ)
    (noise : C(UnitTorus, ℂ)) (hReal : ∀ x, conj (noise x) = noise x) (f k : UnitTorusL2) :
    ⟪fixedMassPerturbation strength ε counterterm noise f, k⟫_ℂ =
      ⟪f, fixedMassPerturbation strength ε counterterm noise k⟫_ℂ := by
  simp only [fixedMassPerturbation, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, torusScaledNoiseOperator, torusMultiplicationCLM_apply,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    torusMultiplication_symmetric noise hReal f k]

theorem fixedMassOperator_inner_symmetric (m strength ε counterterm : ℝ)
    (noise : C(UnitTorus, ℂ)) (hReal : ∀ x, conj (noise x) = noise x) (f k : UnitTorusDomain) :
    ⟪fixedMassOperator m strength ε counterterm noise f, (k : UnitTorusL2)⟫_ℂ =
      ⟪(f : UnitTorusL2), fixedMassOperator m strength ε counterterm noise k⟫_ℂ := by
  rw [fixedMassOperator_eq_bare_add_bounded, fixedMassOperator_eq_bare_add_bounded,
    inner_add_left, inner_add_right, fixedMassPerturbation_inner_symmetric _ _ _ _ hReal]
  simp only [bareDomainOperator, LinearMap.add_apply, LinearMap.smul_apply,
    Submodule.subtype_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    torusFreeGenerator_symmetric, map_sub, map_one, Complex.conj_ofReal, RCLike.conj_to_real]

theorem fixedMassFactor_isUnit_of_injective (m : ℝ) (hm : 0 < m)
    (strength ε counterterm : ℝ) (noise : C(UnitTorus, ℂ))
    (hReal : ∀ x, conj (noise x) = noise x)
    (hInj : Injective (fixedMassFactor m hm strength ε counterterm noise)) :
    IsUnit (fixedMassFactor m hm strength ε counterterm noise) := by
  let V := fixedMassPerturbation strength ε counterterm noise
  exact isUnit_one_add_compactFactor (bareGreen m hm) V V (isCompactOperator_bareGreen m hm)
    (bareGreen_inner_symmetric m hm)
    (fixedMassPerturbation_inner_symmetric strength ε counterterm noise hReal) hInj hInj

private theorem nonunit_fixedMassFactor_kernel_vector (m : ℝ) (hm : 0 < m)
    (strength ε counterterm : ℝ) (noise : C(UnitTorus, ℂ))
    (hReal : ∀ x, conj (noise x) = noise x)
    (hBad : ¬ IsUnit (fixedMassFactor m hm strength ε counterterm noise)) :
    ∃ f : UnitTorusDomain, ‖(f : UnitTorusL2)‖ = 1 ∧
      fixedMassOperator m strength ε counterterm noise f = 0 := by
  let B := fixedMassFactor m hm strength ε counterterm noise
  let A := fixedMassOperator m strength ε counterterm noise
  let G := bareGreen m hm
  have hG := bareGreen_isDomainInverse m hm
  have hNoninj : ¬ Injective B := fun h =>
    hBad (fixedMassFactor_isUnit_of_injective m hm strength ε counterterm noise hReal h)
  obtain ⟨v, w, hEq, hNe⟩ := Function.not_injective_iff.1 hNoninj
  let u : UnitTorusDomain := ⟨G (v - w), hG.inDomain (v - w)⟩
  have hu : (u : UnitTorusL2) ≠ 0 := by
    change G (v - w) ≠ 0
    exact fun h => (sub_ne_zero.mpr hNe)
      ((torusFreeResolvent_injective (L := 1) (m : ℂ) (by exact_mod_cast hm))
        (h.trans G.map_zero.symm))
  have huA : A u = 0 := by
    change A ⟨G (v - w), hG.inDomain (v - w)⟩ = 0
    rw [← fixedMassFactor_apply, map_sub, sub_eq_zero]
    exact hEq
  let c : ℂ := (((‖(u : UnitTorusL2)‖)⁻¹ : ℝ) : ℂ)
  refine ⟨c • u, ?_, ?_⟩
  · change ‖c • (u : UnitTorusL2)‖ = 1
    rw [norm_smul]
    dsimp only [c]
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  · change A (c • u) = 0
    rw [map_smul, huA, smul_zero]

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

/-- Every fixed real residual potential admits only countably many bad
constant shifts, for the actual unbounded operator on the Fourier domain. -/
theorem fixedMassConstantPoles_countable (m : ℝ) (hm : 0 < m) (strength ε counterterm : ℝ)
    (noise : C(UnitTorus, ℂ)) (hReal : ∀ x, conj (noise x) = noise x)
    (hg : coupling strength ε ≠ 0) :
    {z : ℝ | ¬ IsUnit (fixedMassFactor m hm strength ε counterterm
      (noise + ContinuousMap.const UnitTorus (z : ℂ)))}.Countable := by
  classical
  let poles : Set ℝ := {z : ℝ | ¬ IsUnit (fixedMassFactor m hm strength ε counterterm
    (noise + ContinuousMap.const UnitTorus (z : ℂ)))}
  let A := fixedMassOperator m strength ε counterterm noise
  let scalar (z : poles) : ℂ := ((coupling strength ε * (z : ℝ) : ℝ) : ℂ)
  have hChoice (z : poles) : ∃ f : UnitTorusDomain,
      ‖(f : UnitTorusL2)‖ = 1 ∧ A f = scalar z • (f : UnitTorusL2) := by
    obtain ⟨f, hf, hfEq⟩ :=
      nonunit_fixedMassFactor_kernel_vector m hm strength ε counterterm
        (noise + ContinuousMap.const UnitTorus (z : ℂ)) (fun x => by
          simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, map_add, hReal x, Complex.conj_ofReal])
        z.property
    rw [fixedMassOperator_add_constant_mode, LinearMap.sub_apply, LinearMap.smul_apply,
      Submodule.subtype_apply, sub_eq_zero] at hfEq
    exact ⟨f, hf, hfEq⟩
  choose f hNorm hEig using hChoice
  let u (z : poles) : UnitTorusL2 := f z
  have hOrth {z w : poles} (hne : z ≠ w) : ⟪u z, u w⟫_ℂ = 0 := by
    have h := fixedMassOperator_inner_symmetric m strength ε counterterm noise hReal (f z) (f w)
    change ⟪A (f z), u w⟫_ℂ = ⟪u z, A (f w)⟫_ℂ at h
    rw [hEig z, hEig w, inner_smul_left, inner_smul_right] at h
    change conj (scalar z) * ⟪u z, u w⟫_ℂ = scalar w * ⟪u z, u w⟫_ℂ at h
    have hRealScalar (t : poles) : conj (scalar t) = scalar t := Complex.conj_ofReal _
    rw [hRealScalar] at h
    by_contra hn
    have hsc : scalar z = scalar w := mul_right_cancel₀ hn h
    exact hne (Subtype.ext (mul_left_cancel₀ hg (Complex.ofReal_injective hsc)))
  let s (z : poles) := Metric.ball (u z) (1 / 2)
  have hDisj : Pairwise (Disjoint on s) := by
    intro z w hzw
    apply Set.disjoint_left.mpr
    intro p hz hw
    change dist p (u z) < 1 / 2 at hz
    change dist p (u w) < 1 / 2 at hw
    have hTriangle : dist (u z) (u w) < 1 := by
      linarith [dist_triangle (u z) p (u w), dist_comm (u z) p]
    rw [dist_eq_norm] at hTriangle
    have hSq := norm_sub_sq (𝕜 := ℂ) (u z) (u w)
    change (∀ t, ‖u t‖ = 1) at hNorm
    rw [hNorm z, hNorm w, hOrth hzw] at hSq
    simp only [map_zero, mul_zero, sub_zero, one_pow, one_add_one_eq_two] at hSq
    nlinarith [norm_nonneg (u z - u w)]
  have : Countable poles :=
    hDisj.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
      (fun z => ⟨u z, Metric.mem_ball_self (by norm_num)⟩)
  exact this

theorem continuous_unitTorusConstantNoise :
    Continuous (fun z : ℝ => ContinuousMap.const UnitTorus (z : ℂ)) := by
  have hLip : LipschitzWith 1 (fun z : ℂ => ContinuousMap.const UnitTorus z) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hEq : ContinuousMap.const UnitTorus x - ContinuousMap.const UnitTorus y =
        ContinuousMap.const UnitTorus (x - y) := by ext _; rfl
    rw [hEq]
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ => le_rfl
  exact hLip.continuous.comp Complex.continuous_ofReal

/-- Given the independent Gaussian decomposition of the noise, the actual
measurable inverse version is a genuine inverse almost surely. -/
theorem ae_fixedMassInverseVersion_of_independent_constant
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {rest : Ω → C(UnitTorus, ℂ)} {constant : Ω → ℝ}
    (hrest : AEMeasurable rest P) (hconstant : AEMeasurable constant P)
    (hJoint : P.map (fun ω => (rest ω, constant ω)) = (P.map rest).prod uvNormalMeasure)
    (hReal : ∀ᵐ U ∂P.map rest, ∀ x, conj (U x) = U x)
    {m : ℝ} (hm : 0 < m) {strength ε counterterm : ℝ}
    (hstrength : 0 < strength) (hε : 0 < ε) (hε₁ : ε < 1) :
    ∀ᵐ ω ∂P, IsDomainInverse
      (fixedMassOperator m strength ε counterterm (rest ω + ContinuousMap.const UnitTorus (constant ω : ℂ)))
      (fixedMassInverseVersion m hm strength ε counterterm
        (rest ω + ContinuousMap.const UnitTorus (constant ω : ℂ))) := by
  let sample (w : C(UnitTorus, ℂ) × ℝ) := w.1 + ContinuousMap.const UnitTorus (w.2 : ℂ)
  have hS : Continuous sample := continuous_fst.add (continuous_unitTorusConstantNoise.comp continuous_snd)
  let bad : Set (C(UnitTorus, ℂ) × ℝ) :=
    {w | ¬ IsUnit (fixedMassFactor m hm strength ε counterterm (sample w))}
  have hbad : MeasurableSet bad :=
    ((Units.isOpen (R := UnitTorusOperator)).preimage
      ((continuous_fixedMassFactor m hm strength ε counterterm).comp hS)).measurableSet.compl
  have hSections : ∀ᵐ U ∂P.map rest, ∃ poles : Set ℝ, poles.Countable ∧
      ∀ z, (U, z) ∈ bad → z ∈ poles := by
    filter_upwards [hReal] with U hU
    exact ⟨_, fixedMassConstantPoles_countable m hm strength ε counterterm U hU
      (coupling_ne_zero_of_unit_cutoff hstrength hε hε₁), fun _ hz => hz⟩
  filter_upwards [ae_avoid_gaussian_poles hrest hconstant hJoint hbad hSections] with ω hω
  exact fixedMassInverseVersion_isDomainInverse m hm strength ε counterterm (sample (rest ω, constant ω))
    (Classical.not_not.mp hω)

end FixedMass
