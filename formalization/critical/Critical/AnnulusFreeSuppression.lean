import Critical.AnnulusFreeBill
import Critical.AnnulusFreeDeficit

/-! Full moments on ordinary tapes, and the same moments restricted to
the exceptional ordinary-field event, suffice for the Green error. -/
noncomputable section
namespace Critical.Tangent.GreenSum
open MeasureTheory FreeSum
open scoped ENNReal
set_option maxHeartbeats 320000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F G X Y : Ω → ℝ} {Q P H : ℝ}

/-- T is the dimensionless tangent column, F the ordinary heat column. -/
def Suppressed (μ : Measure Ω) (F T : Ω → ℝ) (Q P H : ℝ) : Prop :=
  ∃ (s : Set Ω) (U V : Ω → ℝ), Bill μ U (Q*H) ∧ Bill μ V (Q*(P*H)) ∧
    ∀ᵐ z ∂μ, 0 ≤ T z ∧ T z ≤ U z ∧ 0 ≤ V z ∧ F z ≤ Q ∧
      (z ∈ s → T z ≤ V z) ∧ (z ∉ s → F z ≤ Q*P)

theorem Suppressed.of_event {s : Set Ω} (hs : MeasurableSet s)
    (ht : Bill μ X (Q*H)) (hp : 0 ≤ Q*(P*H))
    (he : eLpNorm X 128 (μ.restrict s) ≤ ENNReal.ofReal (Q*(P*H)))
    (hn : ∀ᵐ z ∂μ, 0 ≤ X z ∧ F z ≤ Q ∧ (z ∉ s → F z ≤ Q*P)) :
    Suppressed μ F X Q P H := by
  refine ⟨s,X,s.indicator X,ht,⟨hp,ht.meas.indicator hs,?_⟩,?_⟩
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict hs]
    exact he
  filter_upwards [hn] with z hz
  exact ⟨hz.1,le_rfl,by rw [Set.indicator]; split <;> first | exact hz.1 | exact le_rfl,
    hz.2.1,fun h => (Set.indicator_of_mem h _).ge,hz.2.2⟩

theorem Suppressed.product (h : Suppressed μ F X Q P H) (hq : 0 ≤ Q) (hp : 0 ≤ P) :
    ∃ U, Bill μ U (2*Q^2*(P*H)) ∧ ∀ᵐ z ∂μ, F z * X z ≤ U z := by
  obtain ⟨s,U,V,hu,hv,he⟩ := h
  refine ⟨_,((hu.scale (Q*P)).add (hv.scale Q)).mono ?_,?_⟩
  · rw [abs_of_nonneg (mul_nonneg hq hp),abs_of_nonneg hq]
    exact le_of_eq (by ring)
  filter_upwards [he] with z hz
  obtain ⟨ha,hb,hc,hd,hh,hi⟩ := hz
  by_cases hs : z ∈ s
  · have hn := mul_nonneg (mul_nonneg hq hp) (ha.trans hb)
    exact (mul_le_mul hd (hh hs) ha hq).trans (le_add_of_nonneg_left hn)
  exact (mul_le_mul (hi hs) hb ha (mul_nonneg hq hp)).trans
    (le_add_of_nonneg_right (mul_nonneg hq hc))

def Window (μ : Measure Ω) (F : Ω → ℝ) (B : ℝ) : Prop :=
  ∃ U, Bill μ U B ∧ ∀ᵐ z ∂μ, F z ≤ U z

theorem pay {C : Type*} [NormedAddCommGroup C] {D : Ω → C} {S T : Ω → ℝ}
    (hq : 1 ≤ Q) (hp : 0 ≤ P) (hh : 0 ≤ H)
    (hl : Suppressed μ F X Q P H) (hr : Suppressed μ G Y Q P H)
    (hs : Window μ S (Q*(P*H))) (ht : Window μ T (Q*(P*H)))
    (he : ∀ᵐ z ∂μ, ‖D z‖ ≤ Q^3 *
      (4*Q*(F z * X z + G z * Y z) + Q*(S z + T z))) :
    eLpNorm D 128 μ ≤ ENNReal.ofReal (18*Q^6*(P*H)) := by
  have hn : 0 ≤ Q := by linarith
  obtain ⟨L,hL,h₁⟩ := hl.product hn hp
  obtain ⟨R,hR,h₂⟩ := hr.product hn hp
  obtain ⟨U,hU,h₃⟩ := hs
  obtain ⟨V,hV,h₄⟩ := ht
  have hc := (((hL.add hR).scale (4*Q)).add ((hU.add hV).scale Q)).scale (Q^3)
  refine le_trans (eLpNorm_mono_ae ?_) (hc.mono ?_).bound
  · filter_upwards [he,h₁,h₂,h₃,h₄] with z hz h₁ h₂ h₃ h₄
    simp only [Real.norm_eq_abs]
    refine hz.trans (le_trans ?_ (le_abs_self _))
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity))
        (mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) hn)) (by positivity)
  rw [abs_of_nonneg (show 0 ≤ Q^3 by positivity),abs_of_nonneg (show 0 ≤ 4*Q by positivity),
    abs_of_nonneg hn]
  have h₅ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (by decide : 5 ≤ 6))
    (mul_nonneg hp hh)
  linarith only [h₅]

end Critical.Tangent.GreenSum
