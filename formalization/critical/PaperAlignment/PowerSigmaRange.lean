import PaperAlignment.PowerSigmaBase
import Critical.TransitArcSpanWeight
import Critical.TransitArcSpanAdvance
import Critical.TransitArcSpanUpdate

/-! A bounded span with a fixed, arbitrary heat ratio. -/
noncomputable section
namespace Critical
variable [HeatRatio]

def thermalSpan : ℝ := 1/(16*heatRatio)
theorem thermalSpan_pos : 0 < thermalSpan :=
  one_div_pos.mpr (mul_pos (by norm_num) heatRatio_pos)
theorem thermalSpan_two : 2 ≤ thermalSpan := by
  rw [thermalSpan,le_div_iff₀ (mul_pos (by norm_num) heatRatio_pos)]
  linarith only [heatRatio_le]
theorem thermalSpan_ge : 1 ≤ thermalSpan := le_trans (by norm_num) thermalSpan_two
theorem thermalSpan_sq : thermalSpan ≤ thermalSpan^2 := by
  rw [sq]
  exact le_mul_of_one_le_left thermalSpan_pos.le thermalSpan_ge
theorem thermalSpan_product : heatRatio*thermalSpan = 1/16 := by
  have hh := heatRatio_pos
  unfold thermalSpan
  field_simp
  ring
theorem thermalSpan_cut {a b : ℝ} (h : a ≤ thermalSpan*b) :
    heatRatio*a ≤ b/16 := by
  have hu := mul_le_mul_of_nonneg_left h heatRatio_pos.le
  rw [← mul_assoc, thermalSpan_product] at hu
  exact hu.trans_eq (by ring)
end Critical
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Arc
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Function
open scoped FixedMass Topology InnerProductSpace ENNReal NNReal
local instance arcWideWeightFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ratioWeightSep : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {F G : Z → ℝ} {a b d A B C D w s t : ℝ} {p : ℕ}


theorem ratio_heat :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {w r t : ℝ}, 0 < w → w ≤ r → r ≤ thermalSpan*w → r ≤ 1 →
      r^2/16 ≤ t → t ≤ r^2/4 →
      ∀ x y : UnitTorus, ‖torusHeatKernel 1 t (x,y)‖ ≤ B*w⁻¹^4*weight w x y := by
  obtain ⟨B,hB,h⟩ := heat_bound
  refine ⟨B*thermalSpan^16,by positivity,?_⟩
  intro w r t hw hr hr' hu h₀ h₁ x y
  have hp := hw.trans_le hr
  have hh := pow_le_pow_left₀ (inv_nonneg.mpr hp.le) (by simpa only [one_div] using one_div_le_one_div_of_le hw hr : r⁻¹ ≤ w⁻¹) 4
  refine (h hp hu h₀ h₁ x y).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hh hB)
    (weight_span thermalSpan_ge hw hp hr' x y) (weight_pos hp _ _).le (by positivity)).trans_eq ?_
  ring

theorem ratio_kernel :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
      {l w : ℝ}, 0 < w → w ≤ Real.exp l → Real.exp l ≤ thermalSpan*w →
      Real.exp l ≤ 1 → 2*Real.pi*Real.exp l ≤ 1 → ∀ x y,
      ‖Force.kernel (matrixHeat G hG) l (x,y)‖ ≤ B*w⁻¹^2*weight w x y := by
  obtain ⟨D,γ,hD,hγ,h⟩ := Gaussian.kernel_bound
  have hh := loss_nonneg γ
  refine ⟨D*loss γ*thermalSpan^16,by positivity,?_⟩
  intro G hG l w hw hl hu h₁ hπ x y
  have he := edge_polynomial hγ (Real.exp_pos l) x y
  have h₀ : Real.exp (-γ*(dist x y/Real.exp l)) ≤ loss γ*(thermalSpan^16*weight w x y) := by
    exact he.trans (mul_le_mul_of_nonneg_left (weight_span thermalSpan_ge hw (Real.exp_pos l) hu x y) hh)
  have ht := (div_le_div_of_nonneg_left hD (pow_pos hw 2) (pow_le_pow_left₀ hw.le hl 2))
  refine (h hG l h₁ hπ x y).trans ((mul_le_mul ht h₀ (Real.exp_nonneg _) (by positivity)).trans_eq ?_)
  rw [inv_pow]
  ring

variable {V : Z → UnitTorusOperator} {hs : 0 < s} {N : ℝ} [IsProbabilityMeasure μ]

theorem ratio_uniform (hw : 0 < w) (hb : 0 < b) (ha : 0 ≤ A)
    (ht : w ≤ t) (hu : t ≤ thermalSpan*w)
    (hm : ∀ f, Measurable fun z => V z f)
    (h : ∀ z, KernelCost hs t A b (V z)) :
    Entries μ p hs w V (1+thermalSpan^16*(A*loss b)) := by
  have ht' := hw.trans_le ht
  have hl := loss_nonneg b
  apply Entries.of_uniform hw (by positivity) hm
  intro z x y
  have hk := weight_pos hw x y
  have he := (h z x y).trans
    (mul_le_mul_of_nonneg_left ((edge_polynomial hb ht' x y).trans
      (mul_le_mul_of_nonneg_left (weight_span thermalSpan_ge hw ht' hu x y) hl)) ha)
  have he' := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le ht 6)
    (norm_nonneg _)).trans he
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [he',hk]

end Critical.Shield.Alarm.OffBall.Source.Arc


end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Arc
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Function
open scoped FixedMass Topology InnerProductSpace ENNReal NNReal
local instance arcSpanAdvanceFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ratioAdvanceSep : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {F G : Z → ℝ} {a b d A B C D w s t : ℝ} {p : ℕ}


variable {V U : Z → UnitTorusOperator}

def RatioStep (C : ℝ) :=
  ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {V U : Z → UnitTorusOperator}
    {M : RealAxis.HeatSymbol} {G : KineticMatrix} (hG : matrixCube G (1/8)),
    M = matrixHeat G hG →
    ∀ {u a b : ℝ}, u ≤ a → a ≤ b → b-a ≤ 1 → radiusTime b ≤ thermalSpan*radiusTime u →
    Real.exp b ≤ 1 → 2*Real.pi*Real.exp b ≤ 1 →
    (∀ z, U z-V z = V z*links M a b*U z) →
    (∀ f, Measurable (fun z => V z f)) → (∀ f, Measurable (fun z => U z f)) →
    (∀ z f g, ⟪V z f,g⟫_ℂ = ⟪f,V z g⟫_ℂ) →
    (∀ z f g, ⟪U z f,g⟫_ℂ = ⟪f,U z g⟫_ℂ) →
    ∀ {A D : ℝ}, 0 < A → 0 < D → ∀ {p : ℕ}, 0 < p →
    Entries μ (2*p) (Force.peeling u) (Real.exp u) V A →
    Entries μ (2*p) (Force.peeling u) (Real.exp u) U D →
      Entries μ p (Force.peeling u) (Real.exp u) (fun z => U z-V z) (C*A*D)

theorem ratio_step : ∃ K : ℝ, 1 ≤ K ∧ RatioStep K := by
  obtain ⟨B,hB,h⟩ := ratio_kernel
  obtain ⟨D,hD,hd⟩ := ratio_heat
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
    have h₀ : radiusTime l ≤ thermalSpan*w^2 := (pow_le_pow_left₀ (Real.exp_pos l).le hs' 2).trans ht
    have hh : w^2 ≤ radiusTime l := pow_le_pow_left₀ hw.le hs 2
    have hw' : Real.exp l ≤ thermalSpan*w := by
      apply le_of_sq_le_sq _ (mul_nonneg thermalSpan_pos.le hw.le)
      rw [mul_pow]
      exact h₀.trans (mul_le_mul_of_nonneg_right thermalSpan_sq (sq_nonneg w))
    have hh' : w^2/16 < radiusTime l/8 := by linarith only [hh,sq_pos_of_pos hw]
    have h₃ := h hG hw hs hw' (hs'.trans hu) ((mul_le_mul_of_nonneg_left hs'
      (by positivity : 0 ≤ 2*Real.pi)).trans hπ)
    refine connector_at (Force.peeling u) l hp hw h₁ h₂ hB hcc hh' ?_ h₃ hm hn hv hv' hA hT hV hU x y
    intro i j
    have := weight_pos hw i j
    refine (hd hw hs hw' (hs'.trans hu) (by rw [show radiusTime u = w^2 from rfl]; unfold radiusTime at hh ⊢; linarith only [hh])
      (by rw [show radiusTime u = w^2 from rfl]; unfold radiusTime at hh ⊢; linarith only [hh,sq_nonneg w]) i j).trans ?_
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


end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Arc
variable [HeatRatio]
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Function
open scoped FixedMass Topology InnerProductSpace ENNReal NNReal
local instance arcSpanUpdateFactRatio : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ratioUpdateSep : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {F G : Z → ℝ} {a b d A B C D w s t : ℝ} {p : ℕ}


variable {V U : Z → UnitTorusOperator} {N : ℝ}

theorem RatioStep.update [IsProbabilityMeasure μ] {K : ℝ} (hk : 1 ≤ K) (h : RatioStep K)
    {M : RealAxis.HeatSymbol} {G : KineticMatrix} (hG : matrixCube G (1/8))
    (hM : M = matrixHeat G hG)
    {u : ℝ} (hua : u ≤ a) (hab : a ≤ b) (hl : b-a ≤ 1) (ht : radiusTime b ≤ thermalSpan*radiusTime u)
    (hu : Real.exp b ≤ 1) (hπ : 2*Real.pi*Real.exp b ≤ 1)
    (he : ∀ z, U z-V z = V z*links M a b*U z)
    (hm : ∀ f, Measurable (fun z => V z f)) (hn : ∀ f, Measurable (fun z => U z f))
    (hv : ∀ z f g, ⟪V z f,g⟫_ℂ = ⟪f,V z g⟫_ℂ)
    (hv' : ∀ z f g, ⟪U z f,g⟫_ℂ = ⟪f,U z g⟫_ℂ)
    (hA : 0 < A) (hD : 0 < D) (hN : 1 ≤ N)
    (hV : Rates μ (Force.peeling u) (Real.exp u) V N A)
    (hU : ∀ p, Entries μ p (Force.peeling u) (Real.exp u) U D) :
    Rates μ (Force.peeling u) (Real.exp u) U N (upgrade K A D) := by
  have hK := zero_lt_one.trans_le hk
  intro p hp
  have h₀ := Scale.pos hN p
  have h₁ := Scale.pos hN (2*p)
  have h₂ : 0 < 2*p := Nat.mul_pos (by decide) hp
  have h₃ := h (μ := μ) (V := V) (U := U) hG hM hua hab hl ht hu hπ he hm hn hv hv'
    (mul_pos hA h₁) hD hp (hV _ h₂) (hU _)
  have h₄ := (hV p hp).add h₃ (Real.exp_pos _) hp (by positivity)
    (by positivity) hn (fun z => by rw [add_comm,sub_add_cancel])
  refine h₄.mono (Real.exp_pos _) (by positivity) ?_
  unfold upgrade
  linarith only [mul_le_mul_of_nonneg_left (Scale.double hN p)
    (by positivity : 0 ≤ K*A*D)]

theorem Rates.insert_ratio [IsProbabilityMeasure μ] {hs : 0 < s} (h : Rates μ hs w V N A)
    (hw : 0 < w) (hr : w ≤ t) (ht : t ≤ thermalSpan*w)
    (hN : 1 ≤ N) (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hm : ∀ f, Measurable fun z => (U z - V z) f)
    (hm' : ∀ f, Measurable fun z => U z f)
    (he : ∀ z f, unitTorusL2Conjugation ((U z-V z) f) =
      (U z-V z) (unitTorusL2Conjugation f))
    (hjump : Source.Moments μ id (Source.raw hs ∘ fun z => U z-V z) t N B 8)
    (hU : ∀ p, Entries μ p hs w U D) :
    Rates μ hs w U N (4*(A+thermalSpan^16*B)+D) := by
  intro p hp
  have h₀ := Scale.pos hN p
  rcases le_total (Scale.price N p) 1 with h₁|h₁
  · have hh : Entries μ p hs w (fun z => U z-V z) (thermalSpan^16*B*Scale.price N p) := by
      have hh := of_point (hw.trans_le hr) hN hb hm he hjump hp h₁
      intro x y
      have hu := weight_pos (hw.trans_le hr) x y
      have hv := weight_pos hw x y
      refine (hh x y).mono (by positivity) ?_
      refine le_trans (mul_le_mul (weight_span thermalSpan_ge hw (hw.trans_le hr) ht x y)
        (div_le_div_of_nonneg_left (mul_nonneg hb h₀.le) (by positivity)
          (pow_le_pow_left₀ hw.le hr 6)) (by positivity) (by positivity)) ?_
      exact (le_of_eq (by ring))
    exact ((h p hp).add hh hw hp (by positivity) (by positivity) hm'
      (fun z => by rw [add_comm,sub_add_cancel])).mono hw (by positivity)
        (by linarith only [mul_nonneg hd h₀.le])
  · exact (hU p).mono hw hd ((le_mul_of_one_le_right hd h₁).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) h₀.le))

end Critical.Shield.Alarm.OffBall.Source.Arc


end

