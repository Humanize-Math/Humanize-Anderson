import Critical.OriginTouchBulk

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchLocalTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

def Rare (P : ProbabilityMeasure Ω) (T : Ω → Op) (A w : ℝ) :=
  ∀ x : UnitTorus, ∃ E : Set Ω, MeasurableSet E ∧ (P : Measure Ω).real E ≤ ((A^64)⁻¹)^4 ∧
    ∀ z ∉ E, ∀ {f : H}, Inside f x (A*w/4) → ‖T z f‖ ≤ ‖f‖

private theorem probability :
    ∀ᶠ A : ℝ in atTop, ∀ b : ℝ, 0 ≤ b → b ≤ 4*A^2 →
      b^4*(1026*Real.exp (-((A^(1/8:ℝ))^2))) ≤ ((A^64)⁻¹)^4 := by
  let k := 8*(8+64*4)
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑k:ℝ) 1 zero_lt_one).comp
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8))).const_mul ((4:ℝ)^4*1026)
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (ge_mem_nhds zero_lt_one)]
    with A ha hh
  intro b hb h
  have hp := zero_lt_one.trans_le ha
  have hr : (A^(1/8:ℝ)) ^ 8 = A := by
    rw [← Real.rpow_mul_natCast hp.le];norm_num
  change 4^4*1026*((A^(1/8:ℝ))^(k:ℝ)*Real.exp (-1*A^(1/8:ℝ))) ≤ 1 at hh
  rw [Real.rpow_natCast,show k=8*(8+64*4) from rfl,pow_mul,hr,neg_one_mul] at hh
  rw [inv_pow,← one_div,le_div_iff₀ (by positivity)]
  have he : Real.exp (-((A^(1/8:ℝ))^2)) ≤ Real.exp (-(A^(1/8:ℝ))) :=
    Real.exp_le_exp.mpr (neg_le_neg (le_self_pow₀ (Real.one_le_rpow ha (by norm_num)) (by decide)))
  refine le_trans ?_ hh
  refine le_trans (b := (4*A^2)^4*(1026*Real.exp (-(A^(1/8:ℝ))))*(A^64)^4) ?_ ?_
  · gcongr
  · exact le_of_eq (by ring)

private theorem local_rate (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ A in atTop, ∀ {w g ε : ℝ}, 0 < ε → 0 < w → 0 < g → g^2 ≤ 64/A →
      (w^2/ε^2)^2 ≤ A^(1/8:ℝ) →
      w^2*(g*(66*(C/ε^2)*(A^(1/8:ℝ)))) ≤ 1 ∧ 2*(A*w/4)/ε+2 ≤ 4*A^2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).eventually
      (eventually_ge_atTop (66*C*8))] with A ha hu
  intro w g ε he hw hg hg' hs
  let u := A^(1/8:ℝ)
  have hp := zero_lt_one.trans_le ha
  have hn : 1 ≤ u := Real.one_le_rpow ha (by norm_num)
  have ht : 0 < u := zero_lt_one.trans_le hn
  have hr : u^8 = A := by
    unfold u
    rw [← Real.rpow_mul_natCast hp.le];norm_num
  have hh : w^2/ε^2 ≤ u := by
    nlinarith only [hn,show (w^2/ε^2)^2 ≤ u from hs]
  have hs' : w/ε ≤ u := by
    have hh' : (w/ε)^2 ≤ u := by rw [div_pow];exact hh
    nlinarith only [hh',hn]
  have hg₀ : g*u^4 ≤ 8 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,← pow_mul,show 4*2=8 by decide,hr]
    exact ((le_div_iff₀ hp).mp hg').trans_eq (by norm_num)
  constructor
  · have hh₀ : (66*C*8)*u*u ≤ u^4 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu ht.le) ht.le).trans
        (by change u*u*u ≤ u^4;rw [show u*u*u=u^3 by ring];exact pow_le_pow_right₀ hn (by decide))
    have h₀ := mul_le_mul_of_nonneg_left hh₀ hg.le
    have h₁ := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 66*C*g*u)
    change w^2*(g*(66*(C/ε^2)*u)) ≤ 1
    rw [show w^2*(g*(66*(C/ε^2)*u)) = 66*C*g*u*(w^2/ε^2) by ring]
    linarith only [h₁,h₀,hg₀]
  · have hu₀ : u ≤ A := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ha
        (by norm_num : (1/8:ℝ) ≤ 1)
    rw [show 2*(A*w/4)/ε = A*(w/ε)/2 by ring]
    linarith only [mul_le_mul_of_nonneg_left (hs'.trans hu₀) hp.le,one_le_pow₀ (n:=2) ha]

open Shield (testing)

theorem local_tail :
    ∀ᶠ A in atTop, ∀ {i : Cutoff}, i.ε * (2*(φ.radius+3)) < 1 →
      ∀ {w g : ℝ}, 0 < w → 0 < g → g^2 ≤ 64/A →
        (w^2/i.ε^2)^2 ≤ A^(1/8:ℝ) → Rare P (source φ W i (w^2) g) A w := by
  obtain ⟨K,hK,hlip⟩ := φ.exists_lipschitz_bound
  let C := physicalNoiseScale φ.radius φ.bound K
  have hb := (abs_nonneg (φ.φ 0)).trans (φ.bounded 0)
  have hc : 0 < C := physicalNoiseScale_pos φ.radius_nonneg hb hK
  filter_upwards [eventually_ge_atTop (1:ℝ),probability,local_rate C hc.le] with A ha hp hr
  intro i hi w g hw hg hg' hs x
  have hi' := i.positive
  obtain ⟨h₁,h₂⟩ := hr hi' hw hg hg' hs
  have ha₀ := zero_lt_one.trans_le ha
  let ξ (x : UnitTorus) (z : Ω) := (φ.sample W i.ε z x).re
  let E := {z | ∃ v ∈ Metric.closedBall x (A*w/4), 66*(C/i.ε^2)*(A^(1/8:ℝ)) < |ξ v z|}
  have hh := microscopicNoise_local_sup_tail hi' φ.radius_nonneg hb hK hi
    (by positivity : 0 ≤ A*w/4) x W φ.smooth.continuous.measurable φ.support φ.bounded hlip ξ
    (fun z => Complex.continuous_re.comp (φ.sample W i.ε z).continuous)
    (fun x => by
      filter_upwards [φ.sample_ae W hi' x] with z hz
      simp [ξ,hz]) (A^(1/8:ℝ)) (Real.one_le_rpow ha (by norm_num))
  refine ⟨toMeasurable μ E,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [Measure.real,measure_toMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hh).trans
      ((ENNReal.toReal_ofReal (by positivity)).trans_le (hp _ (by positivity) h₂))
  · intro z hz f hf
    have hz' : z ∉ E := fun h => hz (subset_toMeasurable μ E h)
    apply Lp.norm_le_norm_of_ae_le
    simp only [source,freeNoise,ContinuousLinearMap.smul_apply]
    let F := torusMultiplication (φ.sample W i.ε z) f
    filter_upwards [hf,Lp.coeFn_smul ((w^2:ℝ):ℂ) ((g:ℂ) • F),
      Lp.coeFn_smul (g:ℂ) F,torusMultiplication_coe (φ.sample W i.ε z) f] with v hv h₃ h₄ h₅
    change ‖(((w^2:ℝ):ℂ) • ((g:ℂ) • F) : H) v‖ ≤ _
    rw [h₃,Pi.smul_apply,h₄,Pi.smul_apply,show F v = _ from h₅]
    by_cases hm : v ∈ testing (A*w/4) x
    · have h₆ : |ξ v z| ≤ 66*(C/i.ε^2)*(A^(1/8:ℝ)) :=
        le_of_not_gt fun h => hz' ⟨v,hm,h⟩
      have hv' : φ.sample W i.ε z v = (ξ v z:ℂ) :=
        Complex.ext rfl (φ.sample_real W i.ε z v)
      rw [norm_smul,norm_smul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),
        Complex.norm_real,Real.norm_of_nonneg hg.le,hv',Complex.norm_real,Real.norm_eq_abs,
        ← mul_assoc g,← mul_assoc]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₆ hg.le) (sq_nonneg w)).trans h₁)
    · simp [hv hm]

end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

