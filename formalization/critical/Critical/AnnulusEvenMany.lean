import Critical.AnnulusEvenUniform

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusEvenManyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot
open scoped ContinuousMap


open VaryMatrix
namespace Room
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "Op" => UnitTorusOperator
local notation "n₀" => (⌊A⌋₊:ℝ)





open Tangent
open Outer.Residual
open scoped ENNReal
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem sample_high {p : ℕ} (hp : 0 < p) (ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    ∀ᶠ A in atTop, ∀ i : Cutoff, A/2 ≤ i.length → i.length ≤ A+2 →
      Even.Bound ν₀ p (ψ.sample (Seed.copy W 0) i.ε) (Real.exp (6*A)) := by
  obtain ⟨H,hH,hh⟩ := Touch.peak_moment ψ (Seed.copy W 0) hp
  filter_upwards [eventually_ge_atTop (40000 : ℝ),eventually_ge_atTop (4*(ψ.radius+3)),
    eventually_ge_atTop H] with A hA hR hH'
  intro i h₁ h₂
  have hl : 1 ≤ i.length := by linarith only [hA,h₁]
  have hp := Real.add_one_le_exp i.length
  have he : 16416 ≤ Real.exp i.length := by linarith only [hp,h₁,hA]
  have hi := i.positive
  have hi' : Real.exp i.length = 1/i.ε := Real.exp_log (one_div_pos.mpr hi)
  have hc : i.ε * (2*(ψ.radius+3)) < 1 := by
    rw [mul_comm,← lt_div_iff₀ hi,← hi']
    linarith only [hp,hR,h₁]
  have hs : 0 < Real.sqrt i.length := Real.sqrt_pos.mpr (zero_lt_one.trans_le hl)
  have hg := one_div_pos.mpr hs
  have hv := hh hl he hc hs hg (by rw [one_div,inv_mul_cancel₀ hs.ne'];norm_num)
  have hu : Touch.peak ψ (Seed.copy W 0) i (Real.sqrt i.length) (1/Real.sqrt i.length) =
      fun z => ‖ψ.sample (Seed.copy W 0) i.ε z‖ := by
    funext z
    rw [Touch.peak,←mul_assoc,one_div,mul_inv_cancel₀ hs.ne',one_mul]
  rw [hu,eLpNorm_norm] at hv
  refine ⟨(Real.exp_pos _).le,(ψ.measurable_sample _ _).aestronglyMeasurable,
    hv.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have h₃ : Real.sqrt i.length ≤ Real.exp (2*A) := by
    refine (Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hl,le_self_pow₀ hl (by decide)⟩).trans ?_
    linarith only [h₂,hA,Real.add_one_le_exp (2*A)]
  have h₄ : H ≤ Real.exp A := by linarith only [hH',Real.add_one_le_exp A]
  rw [show Real.sqrt i.length/i.ε^2 = Real.sqrt i.length*(Real.exp i.length)^2 by
    rw [hi',div_pow,one_pow,mul_one_div]]
  refine (mul_le_mul h₄ (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _))
    (by positivity) (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith only [h₂,hA]


open RollingNoise.Six

theorem signal_high {p : ℕ} (hp : 0 < p) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
      (∀ᶠ u in 𝓝 w, s.Room u) → A/2 ≤ -w.1 →
      Even.Bound ν₀ p (fun z => ‖h.noise z‖ + ‖Gaussian.noiseJet s.surface h.indexScale z‖)
        (Real.exp (7*A)) := by
  obtain ⟨d⟩ := jet_split φ
  filter_upwards [sample_high hp φ W,sample_high hp d.up W,sample_high hp d.down W,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1+‖d.a‖+‖d.b‖))]
      with A ha hu hd hs
  intro s w h hw hL
  have he : h.data.i.length = -w.1 := record_length h.pos w.2.1
  have hl := hL.trans_eq he.symm
  have hh := he.le.trans h.hi
  have h₁ := (ha _ hl hh).norm
  have h₂ := ((hu _ hl hh).scale d.a).sub ((hd _ hl hh).scale d.b) hp.ne'
  have he' := d.sample_eq (Real.exp_pos _) s.surface_coupled h.indexScale (h.interior_scale hw)
  have h₃ : Even.Bound ν₀ p (Gaussian.noiseJet s.surface h.indexScale)
      (‖d.a‖*Real.exp (6*A)+‖d.b‖*Real.exp (6*A)) := by
    refine h₂.major (h.noiseJet_mem hw hp.ne').1 ?_
    exact he'.mono fun _ hz => (congrArg norm hz).le
  refine (h₁.add h₃.norm hp.ne').mono ?_
  refine le_trans (le_of_eq (show _ = (1+‖d.a‖+‖d.b‖)*Real.exp (6*A) by ring)) ?_
  refine (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans_eq ?_
  rw [←Real.exp_add]
  ring_nf


theorem weight_high {p : ℕ} (hp : 0 < p) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
      (∀ᶠ u in 𝓝 w, s.Room u) → A/2 ≤ -w.1 →
      Even.Bound ν₀ p h.firstWeight (Real.exp (9*A)) := by
  let c := 1+‖multiplication‖*(‖(1:Field)‖+‖retain‖)
  filter_upwards [signal_high hp W φ m B,Gauge.account W φ m B,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop c)] with A ha hc he
  intro s w h hw hL
  have hh := ha h hw hL
  have hm := hh.scale ‖retain‖
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hm
  have hb := ((Even.Bound.constant (le_of_eq
    (Real.norm_of_nonneg (norm_nonneg (1:Field))))).add hm hp.ne').scale ‖multiplication‖
  rw [Real.norm_of_nonneg (norm_nonneg multiplication)] at hb
  have hs : s.reserve ≤ Real.exp (8*A) := by
    refine (hc s).reserve.trans_eq ?_
    rw [←Real.exp_nat_mul]
    push_cast
    ring_nf
  refine ((Even.Bound.constant ((Real.norm_of_nonneg s.reserve_pos.le).le.trans hs)).add
    hb hp.ne').mono ?_
  have h₁ : 1 ≤ Real.exp (8*A) := Real.one_le_exp_iff.mpr (by linarith only [s.pos])
  have h₂ : Real.exp (7*A) ≤ Real.exp (8*A) := Real.exp_le_exp.mpr (by linarith only [s.pos])
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right he (Real.exp_pos (8*A)).le).trans_eq
    (show Real.exp A * Real.exp (8*A) = Real.exp (9*A) by rw [←Real.exp_add]; ring_nf))
  unfold c
  rw [add_mul,one_mul,mul_assoc,add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (le_mul_of_one_le_right (norm_nonneg _) h₁)
      (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))) (norm_nonneg _))

end Room
end Gauge
end Critical.Shield.Method.Vary
