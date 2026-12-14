import FixedMass.PhysicalRoughEvent

/-! The local supremum in v9, §3.1, and its moment bound from the
single-threshold rough event and a bounded rescaled kernel. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal InnerProductSpace Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalRoughKernelSupremum {t : ℝ} (ht : 0 < t) (r : ℝ) (V : UnitTorusOperator) (x : UnitTorus) : ℝ :=
  sSup ((uncurry (physicalRoughKernelEnvelope ht r V)) '' (Metric.closedBall x (2 * r) ×ˢ univ))

theorem physicalRoughKernelSupremum_le_iff {t r z : ℝ} (ht : 0 < t) (hr : 0 < r)
    (V : UnitTorusOperator) (x : UnitTorus) : physicalRoughKernelSupremum ht r V x ≤ z ↔
      ∀ x' ∈ Metric.closedBall x (2 * r), ∀ y, physicalRoughKernelEnvelope ht r V x' y ≤ z := by
  let E := Metric.closedBall x (2 * r) ×ˢ (univ : Set UnitTorus)
  let F := uncurry (physicalRoughKernelEnvelope ht r V)
  have hE : IsCompact E := (Metric.isClosed_closedBall.isCompact : IsCompact (Metric.closedBall x (2 * r))).prod isCompact_univ
  have hNonempty : (F '' E).Nonempty := ⟨F (x,x),⟨(x,x),⟨Metric.mem_closedBall_self (by positivity),mem_univ _⟩,rfl⟩⟩
  have hBound : BddAbove (F '' E) := (hE.image (continuous_physicalRoughKernelEnvelope ht r V)).bddAbove
  change sSup (F '' E) ≤ z ↔ _
  rw [csSup_le_iff hBound hNonempty]
  constructor
  · intro h x' hx' y
    exact h _ ⟨(x',y),⟨hx',mem_univ _⟩,rfl⟩
  · rintro h _ ⟨⟨x',y⟩, hp,rfl⟩
    exact h x' hp.1 y

theorem physicalRoughKernelSupremum_nonneg {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (V : UnitTorusOperator) (x : UnitTorus) : 0 ≤ physicalRoughKernelSupremum ht r V x := by
  by_contra! h
  have hVal := (physicalRoughKernelSupremum_le_iff ht hr V x).mp le_rfl x
    (Metric.mem_closedBall_self (by positivity)) x
  have hNonneg : 0 ≤ physicalRoughKernelEnvelope ht r V x x := by
    unfold physicalRoughKernelEnvelope
    positivity
  exact (not_lt_of_ge (hNonneg.trans hVal)) h

theorem measurable_physicalRoughKernelSupremum_of_kernel {Ω : Type*} [MeasurableSpace Ω] {t r : ℝ}
    (ht : 0 < t) (hr : 0 < r) (V : Ω → UnitTorusOperator)
    (hV : ∀ p : UnitTorus × UnitTorus, Measurable (fun ω ↦ physicalHeatSmoothedKernel ht (V ω) p))
    (x : UnitTorus) :
    Measurable (fun ω ↦ physicalRoughKernelSupremum ht r (V ω) x) := by
  apply measurable_of_Iic
  intro z
  have hEq : (fun ω ↦ physicalRoughKernelSupremum ht r (V ω) x) ⁻¹' Iic z =
      physicalRoughKernelGood ht r z V x := by
    ext ω
    exact physicalRoughKernelSupremum_le_iff ht hr (V ω) x
  rw [hEq]
  exact measurableSet_physicalRoughKernelGood_of_kernel ht hr V hV x

theorem measurable_physicalRoughKernelSupremum {Ω : Type*} [MeasurableSpace Ω] {t r : ℝ}
    (ht : 0 < t) (hr : 0 < r) (V : Ω → UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (x : UnitTorus) :
    Measurable (fun ω ↦ physicalRoughKernelSupremum ht r (V ω) x) :=
  measurable_physicalRoughKernelSupremum_of_kernel ht hr V (fun p ↦
    (innerSL ℂ (physicalHeatVector ht p.1)).measurable.comp (hV (physicalHeatVector ht p.2))) x

theorem integral_nonnegative_pow_le_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Measurable X)
    {z C : ℝ} (hz : 0 ≤ z) (hNonneg : ∀ ω, 0 ≤ X ω) (hC : ∀ᵐ ω ∂P, X ω ≤ C) (k : ℕ) :
    (∫ ω, X ω ^ k ∂P) ≤ z ^ k + C ^ k * P.real {ω | z < X ω} := by
  let E := {ω | z < X ω}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hX
  let G := E.indicator (fun _ : Ω ↦ C ^ k)
  have hGi : Integrable G P := (integrable_const _).indicator hE
  have hDom : ∀ᵐ ω ∂P, X ω ^ k ≤ z ^ k + G ω := by
    filter_upwards [hC] with ω hCω
    by_cases h : ω ∈ E
    · rw [show G ω = C ^ k from indicator_of_mem h _]
      exact (pow_le_pow_left₀ (hNonneg ω) hCω _).trans (le_add_of_nonneg_left (pow_nonneg hz _))
    · rw [show G ω = 0 from indicator_of_not_mem h _,add_zero]
      exact pow_le_pow_left₀ (hNonneg ω) (not_lt.mp h) _
  have hXi : Integrable (fun ω ↦ X ω ^ k) P := ((integrable_const (z ^ k)).add hGi).mono'
    (hX.pow_const k).aestronglyMeasurable (hDom.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (hNonneg ω) _)]
      exact hω)
  calc
    _ ≤ ∫ ω, z ^ k + G ω ∂P := integral_mono_ae hXi ((integrable_const _).add hGi) hDom
    _ = _ := by
      rw [integral_add (integrable_const _) hGi, integral_const, measureReal_univ_eq_one, one_smul,
        integral_indicator_const _ hE, smul_eq_mul, mul_comm (C ^ k)]

theorem integral_physicalRoughKernelSupremum_le_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {t r z C : ℝ} (ht : 0 < t) (hr : 0 < r) (hz : 0 ≤ z)
    (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun ω ↦ V ω f))
    (x : UnitTorus) (hC : ∀ᵐ ω ∂P, ∀ x' y, physicalRoughKernelEnvelope ht r (V ω) x' y ≤ C) (k : ℕ) :
    (∫ ω, physicalRoughKernelSupremum ht r (V ω) x ^ k ∂P) ≤
      z ^ k + C ^ k * P.real (physicalRoughKernelGood ht r z V x)ᶜ := by
  have h := integral_nonnegative_pow_le_tail P _ (measurable_physicalRoughKernelSupremum ht hr V hV x)
    hz (fun ω ↦ physicalRoughKernelSupremum_nonneg ht hr (V ω) x)
    (hC.mono fun ω hω ↦ (physicalRoughKernelSupremum_le_iff ht hr (V ω) x).mpr fun x' _ y ↦ hω x' y) k
  have hE : {ω | z < physicalRoughKernelSupremum ht r (V ω) x} = (physicalRoughKernelGood ht r z V x)ᶜ := by
    ext ω
    change (z < physicalRoughKernelSupremum ht r (V ω) x) ↔ ¬ ω ∈ physicalRoughKernelGood ht r z V x
    exact not_le.symm.trans (not_congr (physicalRoughKernelSupremum_le_iff ht hr (V ω) x))
  rwa [hE] at h

theorem eventually_roughTail_mul_pow_le_threshold {c strength C : ℝ} (hc : 0 < c) (hstrength : 0 < strength)
    (hC : 0 ≤ C) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (k : ℕ) :
    ∀ᶠ L : ℝ in atTop, C ^ k * Real.exp (-(c * L * roughThreshold strength L k₀ ^ 2)) ≤
      roughThreshold strength L k₀ ^ k := by
  let e (L : ℝ) := Real.exp (-(c * L * roughThreshold strength L k₀ ^ 2))
  have hSuper := finalRoughTail_superpolynomial hc hstrength hk₀ ((k : ℝ) / 2)
  have hT : Tendsto (fun L ↦ C ^ k * (L ^ ((k : ℝ) / 2) * e L)) atTop (𝓝 0) := by
    apply squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun L hL ↦ by
      dsimp only [e]
      positivity) ?_ (by simpa only [mul_zero] using hSuper.const_mul (C ^ k))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    show C ^ k * (L ^ ((k : ℝ) / 2) * e L) ≤ C ^ k * (L ^ ((k : ℝ) / 2) * (finalRadius L)⁻¹ ^ 4 * e L)
    have hLf : 0 < finalRadius L := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _
    have hLf₁ : finalRadius L ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
    have hInv : 1 ≤ (finalRadius L)⁻¹ ^ 4 := one_le_pow₀ (by simpa only [one_div] using (one_le_div hLf).mpr hLf₁)
    gcongr
    exact le_mul_of_one_le_right (Real.rpow_nonneg (zero_le_one.trans hL) _) hInv
  filter_upwards [hT.eventually_le_const (pow_pos hstrength k), eventually_ge_atTop (1 : ℝ)] with L hSmall hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hBase : (1 : ℝ) ≤ 1 + Real.log L := le_add_of_nonneg_right (Real.log_nonneg hL)
  have hG : strength * L ^ (-1 / 2 : ℝ) ≤ roughThreshold strength L k₀ :=
    le_mul_of_one_le_right (mul_nonneg hstrength.le (Real.rpow_nonneg hL₀.le _)) (one_le_pow₀ hBase)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hG k)
  have hScale : (strength * L ^ (-1 / 2 : ℝ)) ^ k = strength ^ k / L ^ ((k : ℝ) / 2) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hL₀.le,
      show (-1 / 2 : ℝ) * (k : ℝ) = -((k : ℝ) / 2) by ring, Real.rpow_neg hL₀.le]
    exact (div_eq_mul_inv _ _).symm
  rw [hScale, le_div_iff₀ (Real.rpow_pos_of_pos hL₀ _)]
  exact (by
    calc
      C ^ k * e L * L ^ ((k : ℝ) / 2) = C ^ k * (L ^ ((k : ℝ) / 2) * e L) := by ring
      _ ≤ strength ^ k := hSmall)

theorem eventually_integral_physicalRoughKernelSupremum_pow {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {c strength C : ℝ} (hc : 0 < c) (hstrength : 0 < strength)
    (hC : 0 ≤ C) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (k : ℕ) {t r : ℝ → ℝ}
    (ht : ∀ L, 0 < t L) (hr : ∀ L, 0 < r L) (V : ℝ → Ω → UnitTorusOperator)
    (hV : ∀ L f, Measurable (fun ω ↦ V L ω f))
    (hUniform : ∀ᶠ L in atTop, ∀ᵐ ω ∂P, ∀ x y, physicalRoughKernelEnvelope (ht L) (r L) (V L ω) x y ≤ C)
    (hTail : ∀ᶠ L in atTop, ∀ x : UnitTorus,
      P (physicalRoughKernelGood (ht L) (r L) (roughThreshold strength L k₀) (V L) x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c * L * roughThreshold strength L k₀ ^ 2)))) :
    ∀ᶠ L in atTop, ∀ x : UnitTorus,
      (∫ ω, physicalRoughKernelSupremum (ht L) (r L) (V L ω) x ^ k ∂P) ≤
        2 * roughThreshold strength L k₀ ^ k := by
  filter_upwards [hUniform,hTail,eventually_ge_atTop (1 : ℝ),
    eventually_roughTail_mul_pow_le_threshold hc hstrength hC hk₀ k] with L hU hT hL hSmall
  intro x
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hz : 0 ≤ roughThreshold strength L k₀ := mul_nonneg
    (mul_nonneg hstrength.le (Real.rpow_nonneg hL₀.le _)) (pow_nonneg (by linarith [Real.log_nonneg hL]) _)
  have hP : P.real (physicalRoughKernelGood (ht L) (r L) (roughThreshold strength L k₀) (V L) x)ᶜ ≤
      Real.exp (-(c * L * roughThreshold strength L k₀ ^ 2)) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hT x)).trans_eq (ENNReal.toReal_ofReal (Real.exp_nonneg _))
  refine (integral_physicalRoughKernelSupremum_le_tail P (ht L) (hr L) hz (V L) (hV L) x hU k).trans ?_
  linarith only [(mul_le_mul_of_nonneg_left hP (pow_nonneg hC k)).trans hSmall]

end FixedMass
