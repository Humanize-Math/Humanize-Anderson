import Critical.OriginTouchMoment

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchBulkFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchBulkTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

namespace Touch
open scoped ENNReal
variable (ψ : UnitTorusMollifier) {l g s K : ℝ} {Λ : Ω → ℝ} 

/-- Global high moments only pay for interactions outside a large spatial
neighborhood and for the rare samples where the local cutoff is needed. -/
structure Bulk (P : ProbabilityMeasure Ω) (Λ : Ω → ℝ) (A : ℝ) : Prop where
  pos : 1 ≤ A
  one : ∀ z, 1 ≤ Λ z
  meas : Measurable Λ
  sixth : Modulation.Energy P (fun z => Λ z^6) (A^12)

theorem Bulk.nonneg (h : Bulk P Λ A) (z : Ω) : 0 ≤ Λ z := zero_le_one.trans (h.one z)

theorem Bulk.third (h : Bulk P Λ A) :
    Modulation.Energy P (fun z => Λ z^3) (A^6) := by
  have hc : Modulation.Energy P (fun _ => 1) 1 :=
    ⟨zero_le_one,fun _ => zero_le_one,measurable_const,integrable_const _,by simp⟩
  have hh := h.sixth.cross hc
  simp only [mul_one] at hh
  refine ⟨by positivity,fun z => pow_nonneg (h.nonneg z) _,h.meas.pow_const _,?_,?_⟩
  · simpa only [← pow_mul] using hh.1
  · simpa only [← pow_mul] using hh.2

theorem Bulk.rare (h : Bulk P Λ A) {Z : Set Ω} (hs : MeasurableSet Z)
    (hd : 0 ≤ D) (hz : (μ).real Z ≤ D^4) :
    Modulation.Energy P (Z.indicator fun z => Λ z^3) (A^6*D) := by
  let f := Z.indicator (fun _ => (1:ℝ))
  have he : Modulation.Energy P f (D^2) := by
    have heq : (fun z => f z^2) = Z.indicator (fun _ => (1:ℝ)) := by
      ext z
      by_cases h : z ∈ Z <;> simp [f,h]
    refine ⟨by positivity, fun z => Set.indicator_nonneg (fun _ _ => zero_le_one) z,
      measurable_const.indicator hs,?_,?_⟩
    · rw [heq]
      exact (integrable_const _).indicator hs
    · rw [heq,integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one,← pow_mul]
      exact hz
  have hv : (fun z => (Z.indicator (fun u => Λ u^3) z)^2) = fun z => Λ z^6*f z := by
    ext z
    by_cases h : z ∈ Z <;> simp [f,h,← pow_mul]
  have hh := h.sixth.cross he
  refine ⟨by positivity,fun z => Set.indicator_nonneg (fun u _ => h.third.nn u) z,
    h.third.meas.indicator hs,?_,?_⟩
  · rw [hv]
    exact hh.1
  · rw [hv,mul_pow,← pow_mul]
    exact hh.2

private theorem to_power {n : ℕ} (hn : 0 < n) (h : MemLp Λ (n:ℝ≥0∞) μ) :
    (eLpNorm Λ (n:ℝ≥0∞) μ).toReal ^ n = ∫ z, ‖Λ z‖^n ∂μ := by
  rw [h.eLpNorm_eq_integral_rpow_norm (by positivity) (by simp)]
  simp only [ENNReal.toReal_natCast,Real.rpow_natCast]
  have hi : 0 ≤ ∫ z, ‖Λ z‖^n ∂μ := integral_nonneg (fun _ => by positivity)
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hi _),← Real.rpow_mul_natCast hi,
    inv_mul_cancel₀ (by positivity : (n:ℝ) ≠ 0),Real.rpow_one]

theorem bulk_of (ha : 1 ≤ A) (hm : Measurable Λ) (hl : ∀ z, 1 ≤ Λ z)
    (hb : eLpNorm Λ ((12:ℕ):ℝ≥0∞) μ ≤ ENNReal.ofReal (A^2)) : Bulk P Λ A := by
  have hv : MemLp Λ ((12:ℕ):ℝ≥0∞) μ := ⟨hm.aestronglyMeasurable,hb.trans_lt ENNReal.ofReal_lt_top⟩
  have he (z) : (Λ z^6)^2 = ‖Λ z‖^12 := by
    rw [← pow_mul,Real.norm_of_nonneg (zero_le_one.trans (hl z))]
  refine ⟨ha,hl,hm,by positivity,fun z => by positivity,hm.pow_const _,?_,?_⟩
  · simp_rw [he]
    exact hv.integrable_norm_pow (by decide)
  · simp_rw [he]
    rw [← to_power (by decide : 0 < (12:ℕ)) hv]
    have hh := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hb
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hh
    exact (pow_le_pow_left₀ ENNReal.toReal_nonneg hh 12).trans_eq (by ring)

theorem envelope :
    ∀ᶠ A in atTop, ∀ {i : Cutoff}, 1 ≤ i.length → 16416 ≤ Real.exp i.length →
      i.ε * (2*(φ.radius+3)) < 1 → i.ε * (2*(ψ.radius+3)) < 1 →
      ∀ {t g : ℝ}, 0 < t → 0 < g → g*Real.sqrt i.length ≤ 16 → t/i.ε^2 ≤ A →
      ∃ Λ : Ω → ℝ, Bulk P Λ A ∧
        (∀ z, t*‖freeNoise φ W i g z‖ ≤ Λ z) ∧ (∀ z, t*‖freeNoise ψ W i g z‖ ≤ Λ z) := by
  obtain ⟨B,hB,hb⟩ := peak_moment φ W (by decide : 0 < (12:ℕ))
  obtain ⟨C,hC,hc⟩ := peak_moment ψ W (by decide : 0 < (12:ℕ))
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1+B+C)] with A ha ha'
  intro i hL he hi hj t g ht hg hu hs
  let X := peak φ W i t g
  let Y := peak ψ W i t g
  have hx : Measurable X := peak_measurable φ W i _ _
  have hy : Measurable Y := peak_measurable ψ W i _ _
  have h₀ (z) : 0 ≤ X z := peak_nn φ W i ht hg z
  have h₁ (z) : 0 ≤ Y z := peak_nn ψ W i ht hg z
  let F : Ω → ℝ := fun _ => 1
  let Λ := F+X+Y
  have hh (z) : 1+X z+Y z = Λ z := rfl
  refine ⟨Λ,bulk_of ha ((measurable_const.add hx).add hy) (fun z => ?_) ?_,
    fun z => (peak_bound φ W i ht hg z).trans ?_,fun z => (peak_bound ψ W i ht hg z).trans ?_⟩
  · rw [← hh]
    linarith only [h₀ z,h₁ z]
  · have hi' := i.positive
    have hu' : eLpNorm F ((12:ℕ):ℝ≥0∞) μ = ENNReal.ofReal 1 := by
      unfold F
      rw [eLpNorm_const' _ (by norm_num) (by norm_num)]
      simp
    have hf : Measurable F := measurable_const
    refine (eLpNorm_add_le (hf.add hx).aestronglyMeasurable hy.aestronglyMeasurable
      (by norm_num)).trans ((add_le_add
        ((eLpNorm_add_le hf.aestronglyMeasurable hx.aestronglyMeasurable
          (by norm_num)).trans (add_le_add hu'.le (hb hL he hi ht hg hu)))
        (hc hL he hj ht hg hu)).trans ?_)
    rw [← ENNReal.ofReal_add (by norm_num) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have ha₀ := zero_le_one.trans ha
    linarith only [mul_le_mul_of_nonneg_left hs hB.le,mul_le_mul_of_nonneg_left hs hC.le,
      mul_le_mul_of_nonneg_right ha' ha₀,ha]
  · rw [← hh]
    exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (h₁ z))
  · rw [← hh]
    exact le_add_of_nonneg_left (add_nonneg zero_le_one (h₀ z))
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

