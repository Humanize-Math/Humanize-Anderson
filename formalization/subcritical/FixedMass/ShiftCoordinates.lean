import FixedMass.MassShiftLimit

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set CountertermShift
open scoped FixedMass InnerProductSpace Topology

noncomputable section
namespace FixedMass
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Cylinder sets reduce independence of the whole family to finite independence.
See the argument for continuousNoise_map_prod_of_finite in PhysicalInverseGaussian. -/
theorem constant_orthogonal_family (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (w : I → RealTorusL2) (c : RealTorusL2) (hn : ‖c‖ = 1)
    (ho : ∀ i, ⟪w i,c⟫_ℝ = 0) :
    MeasurePreserving (fun ω => ((fun i => W.evaluate (w i) ω), W.evaluate c ω))
      P ((P.map (fun ω i => W.evaluate (w i) ω)).prod (gaussianReal 0 1)) := by
  let A (ω : Ω) (i : I) := W.evaluate (w i) ω
  let constant := W.evaluate c
  let μ := P.map A
  let ν := P.map constant
  let η := P.map (fun ω => (A ω,constant ω))
  have hA : Measurable A := measurable_pi_lambda _ fun _ => W.measurable_evaluate _
  have hconstant : Measurable constant := W.measurable_evaluate _
  have hAC : Measurable (fun ω => (A ω, constant ω)) := hA.prodMk hconstant
  letI : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  letI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hEq : μ.prod ν = η := by
    refine Measure.prod_eq_generateFrom
      (C := measurableCylinders (fun _ : I => ℝ)) (D := {s : Set ℝ | MeasurableSet s})
      generateFrom_measurableCylinders MeasurableSpace.generateFrom_measurableSet
      isPiSystem_measurableCylinders MeasurableSpace.isPiSystem_measurableSet
      ⟨fun _ => univ, fun _ => univ_mem_measurableCylinders _, fun _ => measure_lt_top _ _,
        Set.iUnion_const _⟩
      ν.toFiniteSpanningSetsIn ?_
    intro S hS T hT
    obtain ⟨j, S', hS', rfl⟩ := (mem_measurableCylinders _).mp hS
    have hr : Measurable (j.restrict : (I → ℝ) → (j → ℝ)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply (i : I)
    have hrp : Measurable (Prod.map j.restrict (id : ℝ → ℝ)) := hr.prodMap measurable_id
    have hj : (Prod.map j.restrict (id : ℝ → ℝ)) ⁻¹' (S' ×ˢ T) =
        cylinder (α := fun _ : I => ℝ) j S' ×ˢ T := by
      ext p
      rfl
    rw [← hj, ← Measure.map_apply hrp (hS'.prod hT)]
    rw [cylinder, ← Measure.map_apply hr hS']
    dsimp only [η, μ, ν]
    rw [Measure.map_map hrp hAC, Measure.map_map hr hA]
    change (P.map (fun ω => ((fun i : j => W.evaluate (w i) ω), constant ω))) (S' ×ˢ T) =
      (P.map (fun (ω : Ω) (i : j) => W.evaluate (w i) ω)) S' * (P.map constant) T
    rw [whiteNoise_orthogonal_finite_prod W (fun i : j => w i) c (fun i => ho i)]
    exact Measure.prod_prod S' T

  have hv : ν = gaussianReal 0 1 := (whiteNoise_eval_unitLaw W c hn).trans uvNormalMeasure_eq_gaussian
  rw [hv] at hEq
  exact ⟨hAC,hEq.symm⟩

theorem constant_standard_normal (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) :
    P.map (W.evaluate (torusConstantNoiseTest 1)) = gaussianReal 0 1 := by
  have hc := torusConstantNoiseTest_inner_self (L := 1)
  rw [real_inner_self_eq_norm_sq] at hc
  rw [whiteNoise_eval_unitLaw W _ (by nlinarith [norm_nonneg (torusConstantNoiseTest 1)]),
    uvNormalMeasure_eq_gaussian]

/-- The same shift acts on every coefficient. Countability gives one exceptional set. -/
theorem translate_gaussian_coefficients [Countable I]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (u v : I → RealTorusL2) (d : ℝ) (F : (I → ℝ) → ℝ)
    (hF : Measurable F) (hb : ∃ K, ∀ x, ‖F x‖ ≤ K) :
    (∫ p, F (fun i => W.evaluate (u i) p.1 + W.evaluate (v i) p.2) *
      weight d (W.evaluate (torusConstantNoiseTest 1) p.1) ∂P.prod P) =
    ∫ p, F (fun i => W.evaluate (u i) p.1 + W.evaluate (v i) p.2 -
      d * ⟪unitConstantMode,u i⟫_ℝ) ∂P.prod P := by
  let c := torusConstantNoiseTest 1
  let r (i : I) := ⟪unitConstantMode,u i⟫_ℝ
  let w (i : I) := u i - r i • c
  have he : c = unitConstantMode := by
    apply Lp.ext
    filter_upwards [torusConstantNoiseTest_coe (L := 1), unitConstantMode_coe] with x hx hy
    simpa [hy] using hx
  have hc : ⟪c,c⟫_ℝ = 1 := torusConstantNoiseTest_inner_self (L := 1)
  have ho (i : I) : ⟪w i,c⟫_ℝ = 0 := by
    unfold w
    rw [inner_sub_left, real_inner_smul_left, hc, mul_one, real_inner_comm c (u i), he]
    exact sub_self _
  have hn : ‖c‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hc
    nlinarith [norm_nonneg c]
  let R (ω : Ω) (i : I) := W.evaluate (w i) ω
  let ν := P.map R
  have hR : Measurable R := measurable_pi_lambda _ fun _ => W.measurable_evaluate _
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map hR.aemeasurable
  have hpair := constant_orthogonal_family W w c hn ho
  have hS : MeasurePreserving Prod.swap (P.prod P) (P.prod P) := Measure.measurePreserving_swap
  have hD : MeasurePreserving (fun p : Ω × Ω => ((p.2,R p.1),W.evaluate c p.1))
      (P.prod P) ((P.prod ν).prod (gaussianReal 0 1)) :=
    ((measurePreserving_prodAssoc P ν (gaussianReal 0 1)).symm _).comp
      (((MeasurePreserving.id P).prod hpair).comp hS)
  let B (p : (Ω × (I → ℝ)) × ℝ) (i : I) := p.1.2 i + W.evaluate (v i) p.1.1 + p.2 * r i
  have hB : Measurable B := measurable_pi_lambda _ fun i =>
    (((measurable_pi_apply i).comp measurable_fst.snd).add
      ((W.measurable_evaluate _).comp measurable_fst.fst)).add (measurable_snd.mul_const _)
  obtain ⟨K,hK⟩ := hb
  have ht := integral_translate_of_decomposition hD d (hF.comp hB) ⟨K,fun p => hK _⟩
  have ha : ∀ᵐ ω ∂P, ∀ i, W.evaluate (w i) ω = W.evaluate (u i) ω - r i * W.evaluate c ω := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [W.ae_evaluate_sub (u i) (r i • c), whiteNoise_ae_evaluate_real_smul W (r i) c]
      with ω h₁ h₂
    exact h₁.symm.trans (congrArg (W.evaluate (u i) ω - ·) h₂.symm)
  refine Eq.trans ?_ (ht.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha] with p hp
    refine congrArg (fun y => F y * weight d (W.evaluate c p.1)) (funext fun i => ?_)
    dsimp only [B, R]
    rw [hp i]
    ring
  · apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha] with p hp
    refine congrArg F (funext fun i => ?_)
    dsimp only [B, R]
    rw [hp i]
    unfold r
    ring

end FixedMass
