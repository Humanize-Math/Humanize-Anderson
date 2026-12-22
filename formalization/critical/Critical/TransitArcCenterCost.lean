import Critical.TransitArcAbsolute
import Critical.TransitArcTriangle

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates ProbabilityTheory Topology PAM4D
open TwoLoop.Return.Difference Shield.Method.Vary.Gauge Shield.Alarm.Mass.Force
open scoped NNReal
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N H C D E a b : ℝ} {V W U : Grid 4 → Ω → ℝ} {X Y : Ω → ℝ}

theorem shift_fourth (h : FourthBound μ X C) (a : ℝ) :
    FourthBound μ (fun z => X z + a) C := by
  have he : centered μ (fun z => X z + a) = centered μ X := by
    funext z
    rw [Shield.Alarm.Mass.Force.centered,Shield.Alarm.Mass.Force.centered,integral_add h.integrable (integrable_const a),
      integral_const,measureReal_univ_eq_one,one_smul,add_sub_add_right_eq_sub]
  refine ⟨h.integrable.add (integrable_const _),?_,?_,?_⟩ <;> rw [he]
  · exact h.second
  · exact h.fourth
  exact h.bound

def CenterCost (μ : Measure Ω) (V W : Grid 4 → Ω → ℝ) (a E : ℝ) : Prop :=
  ∀ k, lowProbe k →
    Integrable (V k) μ ∧ Integrable (W k) μ ∧
      (∫ z, |V k z - (W k z + a)| ∂μ) ≤ E

theorem CenterCost.chain (h : CenterCost μ V W a D) (g : CenterCost μ W U b H)
    (he : D + H ≤ E) : CenterCost μ V U (a+b) E := by
  intro k hk
  obtain ⟨hi,hj,hl⟩ := h k hk
  obtain ⟨_,hu,hr⟩ := g k hk
  have h₁ := (hi.sub' (hj.add (integrable_const a))).abs
  have h₂ := (hj.sub' (hu.add (integrable_const b))).abs
  refine ⟨hi,hu,?_⟩
  have h₃ := (hi.sub' (hu.add (integrable_const (a+b)))).abs
  have ht := integral_mono h₃ (h₁.add h₂) (fun z => by
    change |V k z - (U k z + (a+b))| ≤ |V k z - (W k z + a)| + |W k z - (U k z + b)|
    rw [show V k z - (U k z + (a+b)) = (V k z - (W k z + a)) + (W k z - (U k z + b)) by ring]
    exact abs_add_le ..)
  simp only [Pi.add_apply] at ht h₁ h₂
  rw [integral_add h₁ h₂] at ht
  exact ht.trans ((add_le_add hl hr).trans he)

theorem CenterCost.change (h : CenterCost μ V W a D) (hc : AbsoluteCost N C D E)
    (hv : FourthBound μ (V 0) C) (hw : FourthBound μ (W 0) C) :
    LowChange μ N V W E := by
  let U := fun k z => W k z + a
  have hu : LowChange μ N V U E := LowChange.of_absolute hc hv (shift_fourth hw a)
    (fun k hk => ⟨(h k hk).1,(h k hk).2.1.add (integrable_const _)⟩)
    (fun k hk => (h k hk).2.2)
  have he (k) (hk : lowProbe k) : mean μ U k = mean μ W k + a := by
    unfold mean U
    rw [integral_add (h k hk).2.1 (integrable_const a),integral_const,
      measureReal_univ_eq_one,one_smul]
  constructor
  · have hh : variance (U 0) μ = variance (W 0) μ := by
      have hi : Integrable (U 0) μ := (h 0 (.inl rfl)).2.1.add (integrable_const a)
      rw [variance_eq_integral hi.aestronglyMeasurable.aemeasurable,
        variance_eq_integral hw.integrable.aestronglyMeasurable.aemeasurable]
      apply integral_congr_ae
      filter_upwards with z
      have hh := he 0 (.inl rfl)
      unfold mean at hh
      rw [hh]
      change (W 0 z + a - (_ + a))^2 = _
      rw [add_sub_add_right_eq_sub]
    rw [← hh]
    exact hu.variance
  intro i j
  have hh : cosine (mean μ V - mean μ U) i j = cosine (mean μ V - mean μ W) i j := by
    simp only [cosine,Pi.sub_apply,he _ (.inl rfl),he _ (.inr ⟨i,j,.inl rfl⟩),
      he _ (.inr ⟨i,j,.inr rfl⟩)]
    ring
  rw [← hh]
  exact hu.kinetic i j

end Critical.LinearFlow.Meter
