import Critical.ShortAnchorGreen
import Critical.ShortAnchorShift

/-! The six assignments are positive, have mass at most six, and
translate simultaneously with the centered three point function. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 145000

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


namespace Green

private def invariant (hw : 0 < w) (z : Record.Box) (F : Ends → ℝ) :=
  Continuous F ∧ ∀ x : UnitTorus,
    (∫ p, F (p.1-x,p.2-x) ∂green hw z) = ∫ p,F p ∂green hw z

private theorem invariant.plus {F G : Ends → ℝ} (hf : invariant hw z F)
    (hg : invariant hw z G) : invariant hw z (fun p => F p + G p) := by
  letI := finite_green hw z
  have int {f : Ends → ℝ} (h : Continuous f) : Integrable f (green hw z) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hf.1.add hg.1,fun x => ?_⟩
  have hc : Continuous (fun p : Ends => (p.1-x,p.2-x)) := by fun_prop
  have h := integral_add (int (hf.1.comp hc)) (int (hg.1.comp hc))
  simp only [Function.comp_def,hf.2,hg.2] at h
  exact h.trans (integral_add (int hf.1) (int hg.1)).symm

private theorem cont₁ {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {F : X → E → ℝ} (h : Continuous (Function.uncurry F)) (a : E) :
    Continuous (fun x => F x a) :=
  h.comp (continuous_id.prodMk (continuous_const (y := a)))

private theorem six (p : Triple Ends) : invariant hw z (fun s => sixWeight w s p) := by
  let t (s : Ends) := (s.1,s.1)
  let u (s : Ends) := (s.2,s.2)
  have hc (a : UnitTorus) : Continuous (fun s => endWeight w s a) :=
    cont₁ (endWeight_continuous hw) a
  let ok (a : Ends → Ends) := ∀ q : Ends, factor (fun s => pairWeight w (a s) q)
  have hi : ok id := fun q => ⟨_,_,hc q.1,hc q.2,fun _ => rfl⟩
  have ht : ok t := fun q => ⟨_,fun _ => 1,(hc q.1).mul (hc q.2),continuous_const,
    fun _ => (mul_one _).symm⟩
  have hu : ok u := fun q => ⟨fun _ => 1,_,continuous_const,(hc q.1).mul (hc q.2),
    fun _ => (one_mul _).symm⟩
  have test {a b c : Ends → Ends} (ha : ok a) (hb : ok b) (hc : ok c) :
      invariant hw z (fun s => assignment w (a s) (b s) (c s) p) := by
    have h := ((ha p.1.1).prod (hb p.1.2)).prod (hc p.2)
    exact ⟨h.cont,shift hw z h⟩
  exact (((((test hi ht hu).plus hw z (test hi hu ht)).plus hw z
    (test ht hi hu)).plus hw z (test hu hi ht)).plus hw z (test ht hu hi)).plus hw z
    (test hu ht hi)

theorem leading_shift (x : UnitTorus) (p : Triple Ends) :
    leadingDensity hw z (along₃ x p) = leadingDensity hw z p := by
  refine Eq.trans ?_ ((six hw z p).2 x)
  apply integral_congr_ae
  refine .of_forall fun s => ?_
  simp only [sixWeight,assignment,pairWeight,endWeight,slotProd,along₃,along₂,along,
    sub_add_eq_sub_sub]

theorem leading_nonneg (p : Triple Ends) : 0 ≤ leadingDensity hw z p := by
  have ha (a b c : Ends) : 0 ≤ assignment w a b c p :=
    mul_nonneg (mul_nonneg (pairWeight_nonneg _ _ _) (pairWeight_nonneg _ _ _))
      (pairWeight_nonneg _ _ _)
  apply integral_nonneg
  intro s
  unfold sixWeight
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (ha _ _ _) (ha _ _ _))
    (ha _ _ _)) (ha _ _ _)) (ha _ _ _)) (ha _ _ _)

theorem leading_mass : (∫ p, |leadingDensity hw z p| ∂tripleLaw) ≤ 6 := by
  letI := finite_green hw z
  have hp (s : Ends) : IsProbabilityMeasure ((heatPair hw).atPair s) := by
    letI := physicalHeatProbeMeasure_isProbability (smoothing_pos hw) s.1
    letI := physicalHeatProbeMeasure_isProbability (smoothing_pos hw) s.2
    unfold heatPair
    dsimp only
    infer_instance
  have hj (a b c : Ends) : (heatPair hw).join (fun _ => 1) a b c = 1 := by
    letI := hp a
    letI := hp b
    letI := hp c
    simp [Legs.join]
  have hs : Slot (fun _ : Triple Ends => (1:ℝ)) :=
    ⟨measurable_const,1,fun _ => by norm_num⟩
  have h := leading_action hw z hs
  simp only [one_mul,Legs.six,hj,integral_const,smul_eq_mul] at h
  simp only [abs_of_nonneg (leading_nonneg hw z _),h]
  linarith [mass hw z]

end Green
end Critical.ShortTest.ShortAt
