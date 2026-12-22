import Critical.JointCellAdvanceMoment

/-! A resolvent step measured at any earlier heat time in the half-radius interval. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Arc
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Function
open scoped FixedMass Topology InnerProductSpace ENNReal NNReal
local instance tangentPulseAdvanceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {F G : Z → ℝ} {a b d A B C D w s t : ℝ} {p : ℕ}


variable {V U : Z → UnitTorusOperator}

def Lateral (C : ℝ) :=
  ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {V U : Z → UnitTorusOperator}
    {M : RealAxis.HeatSymbol} {G : KineticMatrix} (hG : matrixCube G (1/8)),
    M = matrixHeat G hG →
    ∀ {u a b : ℝ}, u ≤ a → a ≤ b → b-a ≤ 1 → radiusTime b ≤ 2*radiusTime u →
    Real.exp b ≤ 1 → 2*Real.pi*Real.exp b ≤ 1 →
    (∀ z, U z-V z = V z*links M a b*U z) →
    (∀ f, Measurable (fun z => V z f)) → (∀ f, Measurable (fun z => U z f)) →
    (∀ z f g, ⟪V z f,g⟫_ℂ = ⟪f,V z g⟫_ℂ) →
    (∀ z f g, ⟪U z f,g⟫_ℂ = ⟪f,U z g⟫_ℂ) →
    ∀ {A D : ℝ}, 0 < A → 0 < D → ∀ {p : ℕ}, 0 < p →
    Entries μ (2*p) (Force.peeling u) (Real.exp u) V A →
    Entries μ (2*p) (Force.peeling u) (Real.exp u) U D →
      Entries μ p (Force.peeling u) (Real.exp u) (fun z => U z-V z) (C*A*D)

theorem lateral : ∃ K : ℝ, 1 ≤ K ∧ Lateral K := by
  obtain ⟨B,hB,h⟩ := peeled_kernel
  obtain ⟨D,hD,hd⟩ := heat_bound
  obtain ⟨C,hC,hc⟩ := convolution
  let c := C+1
  let d := D+1
  have h₁ : 0 < c := by unfold c; positivity
  have h₂ : 0 < d := by unfold d; positivity
  let K := cost c d B
  have hK : 0 ≤ K := by unfold K cost; positivity
  refine ⟨K+1,le_add_of_nonneg_left hK,?_⟩
  intro Z _ μ _ V U M G hG he u a b hua hab hl ht hu hπ hi hm hn hv hv' A T hA hT p hp hV hU x y
  subst M
  let R := matrixHeat G hG
  let w := Real.exp u
  let f := physicalHeatVector (Force.peeling u) x
  let g := physicalHeatVector (Force.peeling u) y
  have hw : 0 < w := Real.exp_pos _
  have hx := weight_pos hw x y
  have hcc : Convolution w c := by
    intro x y
    have := weight_pos hw x y
    exact (hc hw x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)) this.le)
  have ha : 0 ≤ weight w x y*(K*A*T/w^6) := by positivity
  have hstep (l : ℝ) (hl : l ∈ Ioc a b) :
      Moment μ p (fun z => ‖⟪V z f,connector R l (U z g)⟫_ℂ‖) (weight w x y*(K*A*T/w^6)) := by
    have hs : w ≤ Real.exp l := Real.exp_le_exp.mpr (hua.trans hl.1.le)
    have hs' := Real.exp_le_exp.mpr hl.2
    have h₀ : radiusTime l ≤ 2*w^2 := (pow_le_pow_left₀ (Real.exp_pos l).le hs' 2).trans ht
    have hh : w^2 ≤ radiusTime l := pow_le_pow_left₀ hw.le hs 2
    have hw' : Real.exp l ≤ 2*w := by
      apply le_of_sq_le_sq _ (by positivity)
      exact h₀.trans (by nlinarith only [sq_nonneg w])
    have hh' : w^2/16 < radiusTime l/8 := by linarith only [hh,sq_pos_of_pos hw]
    have h₃ := h hG hw hs hw' (hs'.trans hu) ((mul_le_mul_of_nonneg_left hs'
      (by positivity : 0 ≤ 2*Real.pi)).trans hπ)
    refine connector_at (Force.peeling u) l hp hw h₁ h₂ hB hcc hh' ?_ h₃ hm hn hv hv' hA hT hV hU x y
    intro i j
    have := weight_pos hw i j
    refine (hd hw (hs.trans (hs'.trans hu)) (by rw [show radiusTime u = w^2 from rfl]; linarith only [hh])
      (by rw [show radiusTime u = w^2 from rfl]; linarith only [h₀,sq_nonneg w]) i j).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (by positivity)) this.le
  have hn' := norm_links R hab hl hp ha (hm f) (hn g) hstep
  have he (z) : physicalHeatSmoothedKernel (Force.peeling u) (U z-V z) (x,y) =
      ⟪V z f,links R a b (U z g)⟫_ℂ := by
    rw [hi]
    exact (hv z _ _).symm
  simp_rw [he]
  refine hn'.mono ha (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hA.le) hT.le)
      (by positivity)) hx.le)


end Critical.Shield.Alarm.OffBall.Source.Arc


