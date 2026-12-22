import Critical.ContactClusterSplice

/-! Ordered cumulants with a long argument or two separated groups. -/
noncomputable section
namespace Critical.Shield.Method.Cluster
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm Set Function
open scoped FixedMass NNReal ENNReal Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {Q : Measure Z} [IsProbabilityMeasure Q]
  {j : ℕ} {w c A B R d : ℝ} {x y : I → UnitTorus} {T : Z → Tape j} {F : I → Tape j → ℂ}

def cost (I : Type) [Fintype I] :=
  (1+(Fintype.card (I → Bool) : ℝ))*cumulantWeightSum I

theorem cost_nonneg (I : Type) [Fintype I] : 0 ≤ cost I :=
  mul_nonneg (by positivity) (cumulantWeightSum_nonneg _)

theorem lp {f : Z → ℂ} {p : ℝ≥0∞} (h : ∀ z, ‖f z‖ ≤ B) :
    eLpNorm f p Q ≤ ENNReal.ofReal B := by
  simpa only [measure_univ,ENNReal.one_rpow,one_mul] using
    (eLpNorm_le_of_ae_bound (p := p) (μ := Q) (Eventually.of_forall h))

theorem single {E : ℝ} (hB : 0 ≤ B) (he : 0 ≤ E)
    {X : I → Z → ℂ} (hm : ∀ i, Measurable (X i))
    (h : ∀ i z, ‖X i z‖ ≤ B) (k : I) (hk : ∀ z, ‖X k z‖ ≤ B*E) :
    ‖uvOrderedCumulant Q X‖ ≤ cost I*B^(Fintype.card I)*E := by
  classical
  let f (i : I) := B*(if i = k then E else 1)
  have hn (i : I) : 0 ≤ f i := mul_nonneg hB (by split <;> positivity)
  have hh (i : I) (z : Z) : ‖X i z‖ ≤ f i := by
    by_cases hi : i = k
    · subst i
      simpa only [f,if_true] using hk z
    · simpa only [f,if_neg hi,mul_one] using h i z
  have hp : (∏ i, f i) = B^(Fintype.card I)*E := by
    simp only [f,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
    simp
  refine (norm_uvOrderedCumulant_le_of_slotLpBounds X hm f hn (fun i => lp (hh i))).trans ?_
  rw [hp,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (cumulantWeightSum_nonneg _) (by simp)) (by positivity)) he

theorem basic (hB : 0 ≤ B) {X : I → Z → ℂ} (hm : ∀ i, Measurable (X i))
    (h : ∀ i z, ‖X i z‖ ≤ B) :
    ‖uvOrderedCumulant Q X‖ ≤ cost I*B^(Fintype.card I) := by
  refine (norm_uvOrderedCumulant_le_of_slotLpBounds X hm (fun _ => B) (fun _ => hB)
    (fun i => lp (h i))).trans ?_
  rw [Finset.prod_const,Finset.card_univ]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
    (cumulantWeightSum_nonneg _) (by simp)) (by positivity)

end Critical.Shield.Method.Cluster
