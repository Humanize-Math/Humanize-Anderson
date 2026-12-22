import Critical.AnnulusBallWidth

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearWidthInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem sample_variable (ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    ∀ᶠ A in atTop, ∀ {p : ℕ}, 0 < p → (p:ℝ) ≤ A → ∀ i : Cutoff, A/2 ≤ i.length → i.length ≤ A+2 →
      Even.Bound ν₀ p (ψ.sample (Seed.copy W 0) i.ε) (A^2 / i.ε^2) := by
  obtain ⟨D,hD,hh⟩ := Touch.peak_tail ψ (Seed.copy W 0)
  let C := (1+1*Real.exp 1)*D
  have hC : 0 ≤ C := by unfold C; positivity
  filter_upwards [eventually_ge_atTop (40000 : ℝ),eventually_ge_atTop (4*(ψ.radius+3)),
    eventually_ge_atTop (C^2)] with A hA hR hH'
  intro p hpn hp' i h₁ h₂
  have ha : 0 < A := by linarith only [hA]
  have hH : C*Real.sqrt p ≤ A := by
    refine le_of_sq_le_sq ?_ ha.le
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),sq A]
    exact mul_le_mul hH' hp' (Nat.cast_nonneg _) ha.le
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
  have hb := hh hl he hc hs hg (by rw [one_div,inv_mul_cancel₀ hs.ne']; norm_num)
  have hv := eLpNorm_le_of_gaussian_envelope_tail ν₀
    (Touch.peak_measurable ψ (Seed.copy W 0) i (Real.sqrt i.length) (1/Real.sqrt i.length))
    (Touch.peak_nn ψ (Seed.copy W 0) i hs hg)
    (by positivity : 0 < D*(Real.sqrt i.length/i.ε^2)) le_rfl
    (by simpa only [one_mul] using hb) hpn
  have hu : Touch.peak ψ (Seed.copy W 0) i (Real.sqrt i.length) (1/Real.sqrt i.length) =
      fun z => ‖ψ.sample (Seed.copy W 0) i.ε z‖ := by
    funext z
    rw [Touch.peak,←mul_assoc,one_div,mul_inv_cancel₀ hs.ne',one_mul]
  rw [hu,eLpNorm_norm] at hv
  refine ⟨by positivity,(ψ.measurable_sample _ _).aestronglyMeasurable,
    hv.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hx : 0 < A := by linarith only [hA]
  have h₃ : Real.sqrt i.length ≤ A := Real.sqrt_le_iff.mpr ⟨hx.le,
    by nlinarith only [hA,h₂,sq_nonneg (A-2)]⟩
  refine le_trans (b:=C*Real.sqrt p*(Real.sqrt i.length/i.ε^2)) (le_of_eq ?_) ?_
  · unfold C; ring
  exact (mul_le_mul hH (div_le_div_of_nonneg_right h₃ (sq_nonneg _))
    (by positivity) hx.le).trans_eq (by ring)

open RollingNoise.Six

theorem signal_variable (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ A in atTop, ∀ {p : ℕ}, 0 < p → (p:ℝ) ≤ A → ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
      (∀ᶠ u in 𝓝 w, s.Room u) → A/2 ≤ -w.1 →
      Even.Bound ν₀ p (fun z => ‖h.noise z‖ + ‖Gaussian.noiseJet s.surface h.indexScale z‖)
        (A^4/s.startTime) := by
  obtain ⟨d⟩ := jet_split φ
  filter_upwards [sample_variable φ W,sample_variable d.up W,sample_variable d.down W,
    eventually_ge_atTop (1+‖d.a‖+‖d.b‖),eventually_ge_atTop (1/B)]
      with A ha hu hd hs hb
  intro p hp hp' s w h hw hL
  have he : h.data.i.length = -w.1 := record_length h.pos w.2.1
  have hl := hL.trans_eq he.symm
  have hh := he.le.trans h.hi
  have h₁ := (ha hp hp' _ hl hh).norm
  have h₂ := ((hu hp hp' _ hl hh).scale d.a).sub ((hd hp hp' _ hl hh).scale d.b) hp.ne'
  have he' := d.sample_eq (Real.exp_pos _) s.surface_coupled h.indexScale (h.interior_scale hw)
  have h₃ : Even.Bound ν₀ p (Gaussian.noiseJet s.surface h.indexScale)
      (‖d.a‖*(A^2/h.data.i.ε^2)+‖d.b‖*(A^2/h.data.i.ε^2)) := by
    refine h₂.major (h.noiseJet_mem hw hp.ne').1 ?_
    exact he'.mono fun _ hz => (congrArg norm hz).le
  refine (h₁.add h₃.norm hp.ne').mono ?_
  refine le_trans (le_of_eq (show _ = (1+‖d.a‖+‖d.b‖)*(A^2/h.data.i.ε^2) by ring)) ?_
  have hi : h.data.i.ε = Real.exp (-(-w.1)) := record_scale h.pos w.2.1
  have ht := s.startTime_pos
  have hA := s.pos
  have hx : s.startTime/h.data.i.ε^2 ≤ A := by
    refine le_trans ?_ hb
    rw [hi,Real.exp_neg,inv_pow,div_inv_eq_mul,←Real.exp_nat_mul,le_div_iff₀ hB]
    push_cast
    have hc := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (abs_nonneg (w.2.1.1-1)) :
        B*Real.exp (2*(-w.1)) ≤ _) ht.le
    linarith only [hc,h.clip]
  have hi' := h.data.i.positive
  refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ A^2/h.data.i.ε^2)).trans ?_
  rw [le_div_iff₀ ht]
  exact le_trans (b:=A^3*(s.startTime/h.data.i.ε^2)) (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by ring))


local notation "η₀" => Gaussian.noiseJet s.surface h.indexScale

theorem width_variable (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ A in atTop, ∀ {p : ℕ}, 0 < p → (p:ℝ) ≤ A → ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
      (∀ᶠ u in 𝓝 w, s.Room u) → A/2 ≤ -w.1 →
      Even.Bound ν₀ p h.width (A^5/s.startTime) := by
  let c := q.setup.potential+1+‖multiplication‖*(‖(1:Field)‖+‖retain‖)
  filter_upwards [signal_variable W φ m hB,eventually_ge_atTop c] with A ha he
  intro p hp hp' s w h hw hL
  have ht := s.startTime_pos
  have hA := s.pos
  have hn : 1 ≤ A^4 := one_le_pow₀ (by linarith only [s.large])
  have hm := (ha hp hp' h hw hL).scale ‖retain‖
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hm
  have hb := ((Even.Bound.constant (le_of_eq
    (Real.norm_of_nonneg (show 0 ≤ ‖(1:Field)‖/s.startTime by positivity)))).add hm hp.ne').scale
      ‖multiplication‖
  rw [Real.norm_of_nonneg (norm_nonneg multiplication)] at hb
  refine ((Even.Bound.constant (Real.norm_of_nonneg s.reserve_pos.le).le).add hb hp.ne').mono ?_
  refine le_trans (b:=c*(A^4/s.startTime)) ?_ ((mul_le_mul_of_nonneg_right he
    (by positivity)).trans_eq (by ring))
  unfold c reserve
  rw [add_mul _ _ (A^4/s.startTime),mul_assoc ‖multiplication‖,add_mul ‖(1:Field)‖]
  have h₁ : 1/s.startTime ≤ A^4/s.startTime := div_le_div_of_nonneg_right hn ht.le
  rw [←mul_one_div (q.setup.potential+1),←mul_one_div ‖(1:Field)‖]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (add_nonneg q.setup.bound zero_le_one))
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
      le_rfl) (norm_nonneg _))

end Room
end Gauge
end Critical.Shield.Method.Vary



