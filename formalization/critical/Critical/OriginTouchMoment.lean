import FixedMass.GaussianEnvelopeMoments
import FixedMass.MicroscopicLocalTail
import Critical.OriginSlopeSample

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchMomentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchMomentTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

/-- Scaled norm of a single realization of the mollified field. -/
def peak (t g : ℝ) (z : Ω) := t*(g*‖φ.sample W i.ε z‖)

theorem peak_measurable (t g : ℝ) : Measurable (peak φ W i t g) :=
  ((φ.measurable_sample W i.ε).norm.const_mul g).const_mul t

theorem peak_nn (ht : 0 < t) (hg : 0 < g) (z : Ω) : 0 ≤ peak φ W i t g z := by
  unfold peak
  positivity

theorem peak_bound (ht : 0 < t) (hg : 0 < g) (z : Ω) :
    t*‖freeNoise φ W i g z‖ ≤ peak φ W i t g z := by
  have he := norm_smul_le (g:ℂ) (torusMultiplication (φ.sample W i.ε z))
  rw [Complex.norm_real,Real.norm_of_nonneg hg.le] at he
  exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
    (torusMultiplication_norm_le _) hg.le)) ht.le

theorem peak_tail :
    ∃ B : ℝ, 0 < B ∧ ∀ {i : Cutoff}, 1 ≤ i.length → 16416 ≤ Real.exp i.length →
      i.ε * (2*(φ.radius+3)) < 1 → ∀ {t g : ℝ}, 0 < t → 0 < g → g*Real.sqrt i.length ≤ 16 →
      ∀ u : ℝ, 1 ≤ u →
      (μ) {z | B*(t/i.ε^2)*u < peak φ W i t g z} ≤ ENNReal.ofReal (Real.exp (-(u^2))) := by
  obtain ⟨K,hK,hlip⟩ := φ.exists_lipschitz_bound
  let C := physicalNoiseScale φ.radius φ.bound K
  have hb := (abs_nonneg (φ.φ 0)).trans (φ.bounded 0)
  have hC : 0 < C := physicalNoiseScale_pos φ.radius_nonneg hb hK
  let D := 66*C*32*16
  have hD : 0 < D := by unfold D;positivity
  refine ⟨D,hD,?_⟩
  intro i hL he hi t g ht hg hg' u hu
  have hi' := i.positive
  have hl := Real.one_le_sqrt.mpr hL
  let ξ (x : UnitTorus) (z : Ω) := (φ.sample W i.ε z x).re
  have hh := microscopicNoise_sup_tail hi' i.small.le φ.radius_nonneg hb hK hi W
    φ.smooth.continuous.measurable φ.support φ.bounded hlip ξ
    (fun z => Complex.continuous_re.comp (φ.sample W i.ε z).continuous)
    (fun x => by
      filter_upwards [φ.sample_ae W hi' x] with z hz
      simp [ξ,hz]) (32*Real.sqrt i.length*u) (by nlinarith only [hu,hl])
  have hn := zero_le_one.trans hu
  refine (measure_mono ?_).trans (hh.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro z hz
    by_contra hneg
    have hbd : ‖φ.sample W i.ε z‖ ≤ 66*(C/i.ε^2)*(32*Real.sqrt i.length*u) := by
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro x
      have hz' : φ.sample W i.ε z x = ((φ.sample W i.ε z x).re:ℂ) :=
        Complex.ext rfl (φ.sample_real W i.ε z x)
      rw [hz',Complex.norm_real,Real.norm_eq_abs]
      exact le_of_not_gt fun h => hneg ⟨x,h⟩
    change D*(t/i.ε^2)*u < peak φ W i t g z at hz
    apply not_lt_of_ge _ hz
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd hg.le) ht.le).trans ?_
    calc
      _ = g*Real.sqrt i.length*(66*C*32*(t/i.ε^2)*u) := by ring
      _ ≤ 16*(66*C*32*(t/i.ε^2)*u) := mul_le_mul_of_nonneg_right hg' (by positivity)
      _ = D*(t/i.ε^2)*u := by unfold D;ring
  · rw [show 2/i.ε = 2*Real.exp i.length by
      rw [show Real.exp i.length = 1/i.ε from Real.exp_log (one_div_pos.mpr hi')]
      ring]
    rw [mul_pow,← Real.exp_nat_mul,mul_pow,mul_pow (32:ℝ),
      Real.sq_sqrt (zero_le_one.trans hL)]
    have he' : (2:ℝ)^4*Real.exp ((4:ℕ)*i.length)*(1026*Real.exp (-(32^2*i.length*u^2))) =
        16416*(Real.exp (4*i.length)*Real.exp (-(32^2*i.length*u^2))) := by norm_num;ring
    rw [he']
    refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [hL,mul_le_mul_of_nonneg_right hL (sq_nonneg u),
      mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) hu) (zero_le_one.trans hL)]

theorem peak_moment {n : ℕ} (hn : 0 < n) :
    ∃ B : ℝ, 0 < B ∧ ∀ {i : Cutoff}, 1 ≤ i.length → 16416 ≤ Real.exp i.length →
      i.ε * (2*(φ.radius+3)) < 1 → ∀ {t g : ℝ}, 0 < t → 0 < g → g*Real.sqrt i.length ≤ 16 →
      eLpNorm (peak φ W i t g) (n:ℝ≥0∞) μ ≤ ENNReal.ofReal (B*(t/i.ε^2)) := by
  obtain ⟨D,hD,h⟩ := peak_tail φ W
  refine ⟨(1+1*Real.exp 1)*D*Real.sqrt n,by positivity,?_⟩
  intro i hL he hi t g ht hg hg'
  have hu := i.positive
  refine (eLpNorm_le_of_gaussian_envelope_tail μ (peak_measurable φ W i t g)
    (peak_nn φ W i ht hg) (by positivity : 0 < D*(t/i.ε^2)) le_rfl
    (by simpa only [one_mul] using h hL he hi ht hg hg') hn).trans_eq ?_
  congr 1;ring

end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

