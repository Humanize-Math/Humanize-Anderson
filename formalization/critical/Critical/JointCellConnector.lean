import Critical.JointCellMixed
import Critical.JointCellIntegration

/-! A resolvent increment is a product of two endpoint fields, coupled
by the differentiated free Green multiplier. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Arc
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Function
open scoped FixedMass Topology InnerProductSpace ENNReal NNReal
local instance arcConnectorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 540000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {F G : Z → ℝ} {a b d A B C D w s t : ℝ} {p : ℕ}


variable {V U : Z → UnitTorusOperator}

def cost (C D B : ℝ) := C^2*B*(C*D)^2

private theorem pair_average [IsProbabilityMeasure μ]
    (hp : 0 < p) (hw : 0 < w) (hc : 0 < C) (hA : 0 ≤ A)
    (hc' : Convolution w C) (x y : UnitTorus) (X : Z → UnitTorus × UnitTorus → ℂ)
    (hm : ∀ u, Measurable fun z => X z u) (hc'X : ∀ z, Continuous (X z))
    (h : ∀ u, Moment μ p (fun z => ‖X z u‖) (lanes w x y u*A)) :
    Moment μ p (fun z => ‖∫ u, X z u ∂haar‖)
      ((C*w^4)^2 * weight w x y*A) := by
  have hX : Measurable (uncurry X) :=
    (measurable_uncurry_of_continuous_of_measurable (u := fun u z => X z u)
      hc'X hm).comp measurable_swap
  have hY : Measurable (fun z => ‖∫ u, X z u ∂haar‖) :=
    (hX.stronglyMeasurable.integral_prod_right' (ν := haar)).measurable.norm
  have hl := (lanes_cont hw x y).integrable_of_hasCompactSupport
    (μ := haar) (HasCompactSupport.of_compactSpace _)
  have h₅ := Moment.weighted haar hp hA (fun z u => ‖X z u‖) hX.norm _
    (lanes_cont hw x y).measurable hl (lanes_pos hw x y) h
  have h₇ : 0 ≤ ∫ z, lanes w x y z ∂haar := integral_nonneg (fun z => (lanes_pos hw x y z).le)
  refine (h₅.dom zero_le_one hY (fun z => ?_)).mono (by positivity) ?_
  · rw [one_mul,abs_of_nonneg (norm_nonneg _)]
    exact (norm_integral_le_integral_norm (X z) (μ := haar)).trans (le_abs_self _)
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (hc'.twice hw hc.le x y) hA

private theorem moment_connector [IsProbabilityMeasure μ] {G : RealAxis.HeatSymbol}
    (l : ℝ) (hp : 0 < p) (hw : 0 < w) (hc : 0 < C) (hA : 0 ≤ A)
    (hc' : Convolution w C) (x y : UnitTorus) {L R : Z → UnitTorusL2}
    (hL : Measurable L) (hR : Measurable R)
    (h : ∀ u : UnitTorus × UnitTorus, Moment μ p
      (fun z => ‖⟪L z,Force.H l u.1⟫_ℂ * Force.kernel G l u * ⟪Force.H l u.2,R z⟫_ℂ‖)
      (lanes w x y u*A)) :
    Moment μ p (fun z => ‖⟪L z,connector G l (R z)⟫_ℂ‖)
      ((C*w^4)^2 * weight w x y*A) := by
  let X (z : Z) (u : UnitTorus × UnitTorus) :=
    ⟪L z,Force.H l u.1⟫_ℂ * Force.kernel G l u * ⟪Force.H l u.2,R z⟫_ℂ
  have hm (u : UnitTorus × UnitTorus) : Measurable (fun z => X z u) :=
    ((measured_inner hL (measurable_const (a := Force.H l u.1))).mul
      (measurable_const (a := Force.kernel G l u))).mul
      (measured_inner (measurable_const (a := Force.H l u.2)) hR)
  have hc'X (z : Z) : Continuous (X z) :=
    (((continuous_const (y := L z)).inner ((Force.h_cont l).comp continuous_fst)).mul
      (Force.kernel_cont G l)).mul (((Force.h_cont l).comp continuous_snd).inner
      (continuous_const (y := R z)))
  let Y z := ⟪L z,connector G l (R z)⟫_ℂ
  have he : Y = (fun z => ∫ u, X z u ∂haar) := by
    funext z
    exact (Force.resolve G l (L z) (R z)).symm
  change Moment μ p (fun z => ‖Y z‖) _
  rw [he]
  exact pair_average hp hw hc hA hc' x y X hm hc'X h

private theorem moment_link {L R : Z → UnitTorusL2} (hL : Measurable L) (hR : Measurable R)
    (f g : UnitTorusL2) (c : ℂ) (ha : 0 < a) (hb : 0 < b) (hd : ‖c‖ ≤ d)
    (hf : Moment μ (2*p) (fun z => ‖⟪L z,f⟫_ℂ‖) a)
    (hg : Moment μ (2*p) (fun z => ‖⟪R z,g⟫_ℂ‖) b) :
    Moment μ p (fun z => ‖⟪L z,f⟫_ℂ*c*⟪g,R z⟫_ℂ‖) (d*a*b) := by
  have hF := measured_inner hL (measurable_const (a := f))
  have hG := measured_inner hR (measurable_const (a := g))
  have hY := ((hF.mul (measurable_const (a := c))).mul
    (measured_inner (measurable_const (a := g)) hR)).norm
  rw [← mul_one a] at hf
  rw [← mul_one b] at hg
  have hh := Moment.pair hF.norm hG.norm hY ha hb ((norm_nonneg _).trans hd) hf hg (fun z => by
    simp only [abs_of_nonneg (norm_nonneg _),norm_mul]
    rw [norm_inner_symm g (R z),mul_comm ‖⟪L z,f⟫_ℂ‖]
    rw [abs_of_nonneg (by positivity : 0 ≤ ‖c‖*‖⟪L z,f⟫_ℂ‖*‖⟪R z,g⟫_ℂ‖)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (norm_nonneg ⟪L z,f⟫_ℂ))
      (norm_nonneg ⟪R z,g⟫_ℂ))
  rwa [one_pow,mul_one] at hh

theorem connector_at [IsProbabilityMeasure μ] {s : ℝ} (hs : 0 < s) {G : RealAxis.HeatSymbol}
    (l : ℝ) (hp : 0 < p) (hw : 0 < w) (hc : 0 < C) (hd : 0 < D) (hb : 0 ≤ B)
    (hc' : Convolution w C) (ht : s < radiusTime l/8)
    (hd' : ∀ x y, ‖torusHeatKernel 1 (radiusTime l/8-s) (x,y)‖ ≤ D*w⁻¹^4*weight w x y)
    (hb' : ∀ x y, ‖Force.kernel G l (x,y)‖ ≤ B*w⁻¹^2*weight w x y)
    (hm : ∀ f, Measurable (fun z => V z f)) (hn : ∀ f, Measurable (fun z => U z f))
    (hv : ∀ z f g, ⟪V z f,g⟫_ℂ = ⟪f,V z g⟫_ℂ)
    (hu : ∀ z f g, ⟪U z f,g⟫_ℂ = ⟪f,U z g⟫_ℂ)
    (ha : 0 < a) (hd₁ : 0 < d) (hV : Entries μ (2*p) hs w V a)
    (hU : Entries μ (2*p) hs w U d) (x y : UnitTorus) :
    Moment μ p (fun z => ‖⟪V z (physicalHeatVector hs x),
        connector G l (U z (physicalHeatVector hs y))⟫_ℂ‖)
      (weight w x y * (cost C D B*a*d/w^6)) := by
  have h₁ := hV.mixed (Nat.mul_pos (by decide) hp) hw ha.le hc.le hd.le hm hv hc'
    (Force.eighth l) ht hd'
  have h₂ := hU.mixed (Nat.mul_pos (by decide) hp) hw hd₁.le hc.le hd.le hn hu hc'
    (Force.eighth l) ht hd'
  let H := B*w⁻¹^2 * (C*D*a/w^6) * (C*D*d/w^6)
  have h₃ : 0 ≤ H := by unfold H; positivity
  have hx : (C*w^4)^2 * weight w x y*H = weight w x y*(cost C D B*a*d/w^6) := by
    unfold H cost
    field_simp
    ring
  rw [← hx]
  refine moment_connector l hp hw hc h₃ hc' x y (hm _) (hn _) ?_
  intro u
  have hu₁ := weight_pos hw x u.1
  have hu₂ := weight_pos hw y u.2
  have he := moment_link (hm (physicalHeatVector hs x)) (hn (physicalHeatVector hs y))
    (Force.H l u.1) (Force.H l u.2) (Force.kernel G l u)
    (by positivity : 0 < weight w x u.1*(C*D*a/w^6))
    (by positivity : 0 < weight w y u.2*(C*D*d/w^6)) (hb' u.1 u.2)
    (h₁ x u.1) (h₂ y u.2)
  unfold H lanes
  rw [show weight w u.2 y = weight w y u.2 by unfold weight; rw [dist_comm]]
  convert he using 1
  ring

end Critical.Shield.Alarm.OffBall.Source.Arc
