import Critical.ShortAnchorLead

/-! Average a single end weight over all translations before estimating
the other factors uniformly. No uniformity in the cutoff is required
of the pointwise bound on this first factor. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

local notation "d₀" => y.random hw h₁ z
local notation "e₀" => y.heated hw h₁ z
local notation "μ₀" => (normalProduct P : Measure (Ω × ℝ))
local notation "ν₀" => (volume : Measure UnitTorus)
local notation "r₀" => y.rawDensity hw h₁ z (μ₀)
local notation "f₀" => preProfile hw h₁ z


structure Average (A : Ends → ℝ) (C : ℝ) : Prop where
  cont : Continuous A
  pinned : ∀ p : Ends, (∫ x, |A (along x p)| ∂ν₀) ≤ C

namespace Average

variable {X : Type} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m]
  {A : Ends → ℝ} {C : ℝ} (h : Average A C)

include h in
private theorem average (e : UnitTorus → X ≃ᵐ X)
    (hp : ∀ x, MeasurePreserving (e x) m m) {U : X → ℝ} (hi : Integrable U m)
    (hu : ∀ x p, U (e x p) = U p) {proj : X → Ends} (hm : Measurable proj)
    (ht : ∀ x p, proj (e x p) = along x (proj p)) :
    Integrable (fun p => |A (proj p)| * |U p|) m ∧
      (∫ p, |A (proj p)| * |U p| ∂m) ≤ C*(∫ p, |U p| ∂m) := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn h.cont.continuousOn
  have hb (p : Ends) : |A p| ≤ B := hB p (Set.mem_univ _)
  let G (p : X) := |A (proj p)| * |U p|
  let F (a : UnitTorus) (p : X) := |A (along a (proj p))| * |U p|
  have hg : Integrable G m := by
    refine (hi.abs.const_mul B).mono'
      (((h.cont.measurable.comp hm).abs.aestronglyMeasurable).mul hi.abs.aestronglyMeasurable)
      (.of_forall fun p => ?_)
    simp only [G,norm_mul,Real.norm_eq_abs,abs_abs]
    exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)
  have he (x : UnitTorus) : (∫ p,F x p ∂m) = ∫ p,G p ∂m := by
    refine Eq.trans ?_ ((hp x).integral_comp' G)
    apply integral_congr_ae
    exact .of_forall fun p => by simp only [F,G,hu,ht]
  have hm' : Measurable (fun u : UnitTorus × X => along u.1 (proj u.2)) :=
    (measurable_fst.add (hm.fst.comp measurable_snd)).prodMk
      (measurable_fst.add (hm.snd.comp measurable_snd))
  have hi' : Integrable (Function.uncurry F) ((ν₀).prod m) := by
    refine ((integrable_const (μ := ν₀) B).mul_prod hi.abs).mono'
      (((h.cont.measurable.comp hm').abs.aestronglyMeasurable).mul
        (hi.abs.aestronglyMeasurable.snd)) (.of_forall fun p => ?_)
    simp only [Function.uncurry,F,norm_mul,Real.norm_eq_abs,abs_abs]
    exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)
  refine ⟨hg,?_⟩
  have hs : (∫ x, ∫ p,F x p ∂m ∂ν₀) = ∫ p,G p ∂m := by
    simp only [he,integral_const,measureReal_univ_eq_one,one_smul]
  refine hs.symm.trans_le ?_
  rw [integral_integral_swap hi',← integral_const_mul]
  apply integral_mono hi'.integral_prod_right (hi.abs.const_mul C)
  intro p
  dsimp only [F,Function.uncurry]
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (h.pinned _) (abs_nonneg _)

private def pair (a : UnitTorus) := (MeasurableEquiv.addLeft a).prodCongr
  (MeasurableEquiv.addLeft a)

private theorem pair_shift (a : UnitTorus) :
    MeasurePreserving (pair a) endpointLaw endpointLaw :=
  (measurePreserving_add_left (ν₀) a).prod (measurePreserving_add_left (ν₀) a)

include h in
theorem triple {U : Triple Ends → ℝ} (hi : Integrable U tripleLaw)
    (hu : ∀ x p, U (along₃ x p) = U p) :
    Integrable (fun p => |A p.1.1| * |U p|) tripleLaw ∧
      (∫ p, |A p.1.1| * |U p| ∂tripleLaw) ≤ C*(∫ p, |U p| ∂tripleLaw) :=
  h.average (fun a => ((pair a).prodCongr (pair a)).prodCongr (pair a))
    (fun a => ((pair_shift a).prod (pair_shift a)).prod (pair_shift a)) hi hu
    measurable_fst.fst (fun _ _ => rfl)

include h in
theorem four {U : Four → ℝ} (hi : Integrable U fourthLaw)
    (hu : ∀ x p, U (along₄ x p) = U p) :
    Integrable (fun p => |A p.1.1| * |U p|) fourthLaw ∧
      (∫ p, |A p.1.1| * |U p| ∂fourthLaw) ≤ C*(∫ p, |U p| ∂fourthLaw) :=
  h.average (fun a => ((pair a).prodCongr (pair a)).prodCongr ((pair a).prodCongr (pair a)))
    (fun a => ((pair_shift a).prod (pair_shift a)).prod ((pair_shift a).prod (pair_shift a)))
    hi hu measurable_fst.fst (fun _ _ => rfl)

end Average
end Critical.ShortTest.ShortAt
