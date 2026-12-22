import PaperAlignment.CommonTails
import Critical.ContactVolumeMean

/-! Off-diagonal estimates on the physical strip, including both
one-sided choices at integer boundaries. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}


/-- The measured physical effective field, normalized by the sixth power
of the radius. The two legs can be either the full or reduced heat vectors. -/
def smoothEntry (y : Contact (Space Ω) β) (f : UnitTorus → UnitTorusL2)
    (w : Space Ω) (p : UnitTorus × UnitTorus) :=
  ((y.S^3:ℝ):ℂ)*⟪f p.1,y.field w (f p.2)⟫_ℂ

theorem smoothEntry_estimate {f : UnitTorus → UnitTorusL2} {c : ℝ} (hc : c ≤ 1/4)
    (ht : y.S = Real.exp t^2) (w : Space Ω) (p : UnitTorus × UnitTorus)
    (he : y.rawKernel hc w p = (y.S:ℂ)*⟪f p.1,y.field w (f p.2)⟫_ℂ)
    {R : ℝ} (h : ‖y.rawKernel hc w p‖ ≤ D / Real.exp t^4*R) :
    ‖smoothEntry y f w p‖ ≤ D*R := by
  have he' : smoothEntry y f w p = ((y.S^2:ℝ):ℂ)*y.rawKernel hc w p := by
    rw [smoothEntry,he,←mul_assoc,←Complex.ofReal_mul,pow_succ]
  rw [he',norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),ht]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by field_simp; ring)


theorem paper_common_tail (P : ProbabilityMeasure Ω) (hβ : 0 < β) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ M in atTop,
      ∀ {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
        {φ : UnitTorusMollifier} {q : Plan β} {m : Method q.setup}
        {a : Course (Space Ω) m} {i : ℕ} {x : Trajectory.Body}
        {B J t : ℝ} {y : Contact (Space Ω) β},
        StripChoice W φ m B M x a → Trajectory.Body.Safe β J M x →
        Face a t i → Solution a i t y → t ≤ -β*M →
        ∀ (w : Space Ω) (p : UnitTorus × UnitTorus) (u : ℝ),
          u*Real.exp t ≤ dist p.1 p.2 →
          ‖smoothEntry y y.fullVector w p‖ ≤ C*Real.exp (-γ*u) ∧
          ‖smoothEntry y y.reducedVector w p‖ ≤ C*Real.exp (-γ*u) := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨D,γ,hD,hγ,h₁⟩ := Contact.raw_decay (Ω := Space Ω) hβ hc
  obtain ⟨E,δ,hE,hδ,h₂⟩ := Contact.quarter_decay (Ω := Space Ω) hβ hc
  refine ⟨max D E,min γ δ,le_max_of_le_left hD,lt_min hγ hδ,?_⟩
  filter_upwards [Spatial.face_large hβ,eventually_ge_atTop (0:ℝ)] with M hs hM
  intro W φ q m a i x B J t y h hx hf hy ht w p u hu
  obtain ⟨G,hG,ha,he,hv⟩ := h.prepared hx hf hy
  have hw := Real.exp_pos t
  have hsmall := hs.shrink hw (show Real.exp t ≤ 2*Real.exp (-β*(M/2)) by
    refine le_trans (Real.exp_le_exp.mpr ?_) (le_mul_of_one_le_left
      (Real.exp_pos _).le (by norm_num : (1:ℝ) ≤ 2))
    linarith only [mul_nonneg hβ.le hM,ht])
  have mono {c : ℝ} (h : min γ δ ≤ c) :
      Real.exp (-c*(dist p.1 p.2/Real.exp t)) ≤ Real.exp (-(min γ δ)*u) := by
    rw [Real.exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
    exact (mul_le_mul_of_nonneg_left ((le_div_iff₀ hw).mpr hu)
      (le_min hγ.le hδ.le)).trans
      (mul_le_mul_of_nonneg_right h (div_nonneg dist_nonneg hw.le))
  constructor
  · have hh := h₁ hw hsmall.unit hsmall.pi hG y w ha he (hv w) p.1 p.2
    exact (smoothEntry_estimate _ he w p (y.full_field w p.1 p.2) hh).trans
      (mul_le_mul (le_max_left D E) (mono (min_le_left _ _))
        (Real.exp_pos _).le (le_max_of_le_left hD))
  · have hh := h₂ hw hsmall.unit hsmall.pi hG y w ha he (hv w) p.1 p.2
    exact (smoothEntry_estimate _ he w p (y.quarter_field w p.1 p.2) hh).trans
      (mul_le_mul (le_max_right D E) (mono (min_le_right _ _))
        (Real.exp_pos _).le (le_max_of_le_left hD))

#print axioms paper_common_tail
end Critical.Shield.Reset
