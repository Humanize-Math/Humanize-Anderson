import Critical.ClockWickFlux

/-! A uniform bound on the derivative of the scalar covariance. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

open TwoLoop.Physical.Character
variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {r : b.Retained} {j : ℕ} {t : ℝ}


open TwoLoop.Physical TwoLoop.Quadrature TwoLoop.Return.Difference

variable {N δ : ℝ}



theorem variance_source (ho : b.p.Origin W φ L B)
    (hj : j ≤ r.k) (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    flux r j t = 2*Mass.triple μ₀ (r.field j t) b.p.a t +
      8*TwoLoop.Physical.amplitude r j t * r.profile j t := by
  obtain ⟨Q,hQ,hk,ha⟩ := ho.reference j
  have hu : (b.p.pre j).ref.D = b.p.a.D := by rw [ha,hk,matrixKinetic_eq_heat]
  have hm := ho.bounded j ((hj.trans r.prior).trans b.inside.le)
  have hp := div_nonneg q.setup.bound (micro_pos ho.start.hl ho.start.hb b.p.i).le
  have hi := Moment.split (μ:=μ₀) (r.xMoment ho.regular hj hu hp hm)
    (r.yMoment ho.regular hj hu hp hm) ht (Mass.factor b.p.a t)
  rw [TwoLoop.Physical.flux,hi,Mass.triple_eq μ₀ _ _ _ (r.field_symm ho hj ht)]
  have he : b.p.a.ω 0 = 1 := by rw [ha]; exact symbol_zero
  have hb : (∫ z, r.X j t z ∂μ₀) = M r j 0 t := rfl
  change _ + 4*Mass.factor b.p.a t * (∫ z, r.X j t z ∂μ₀) * r.profile j t =
    2*Mass.connected μ₀ (r.X j t) (r.Y j t) (Mass.factor b.p.a t) + _
  rw [hb,TwoLoop.Physical.amplitude,Mass.factor,he,freeHeatSymbol,mul_one]
  ring

theorem wick_scalar_cost {A H C T M N : ℝ} (hN : 1 ≤ N) (hM : N ≤ M)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hc : 4*C*tiny N ≤ 1/2) (ha : 1024*A*H*tiny N ≤ 1/2)
    (h : |T| ≤ 2*(C*tiny M^759) + 8*(A*(64/M))*(H/M)) : |T| ≤ tiny N^750 := by
  have hn := zero_lt_one.trans_le hN
  have hm := hn.trans_le hM
  have hz := tiny_pos hn
  have h₀ : tiny M ≤ tiny N := Real.rpow_le_rpow_of_nonpos hn hM (by norm_num)
  have h₁ : tiny M^759 ≤ tiny N^751 :=
    (pow_le_pow_left₀ (tiny_pos hm).le h₀ _).trans
      (pow_le_pow_of_le_one hz.le (tiny_small hN) (by decide))
  have h₂ : M⁻¹*M⁻¹ ≤ tiny N^751 := by
    rw [← tiny_512 hm,← pow_add]
    exact (pow_le_pow_left₀ (tiny_pos hm).le h₀ _).trans
      (pow_le_pow_of_le_one hz.le (tiny_small hN) (by decide))
  rw [div_eq_mul_inv,div_eq_mul_inv] at h
  linarith only [h,pow_nonneg hz.le 750,mul_le_mul_of_nonneg_left h₁ hC,
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg hA hH),
    mul_le_mul_of_nonneg_right hc (pow_nonneg hz.le 750),
    mul_le_mul_of_nonneg_right ha (pow_nonneg hz.le 750)]

theorem PeelControl.variance_speed (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
        |flux r j t| ≤ tiny N^750 := by
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨D,C,A,γ,η,_,hC,_,hγ,_,hp⟩ := Visit.Retained.slot_prices W φ m (L+1) B
    d.profiles hz (half_pos e.rate) (by decide : 0 < 3) (by decide)
  have hw := price_uniform (n:=3) hC (cumulantWeightSum_nonneg (Fin 3)) hγ zero_lt_one
    (by decide : 759+6 ≤ 255*3) (by decide)
  obtain ⟨F,hF,hf⟩ := flux_price (μ:=μ₀)
  obtain ⟨X,hX⟩ := eventually_atTop.mp ((h.slot_windows (scope:=scope)).and (hp.and hw))
  filter_upwards [h.profile_uniform (scope:=scope) hb d, eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop X,tiny_margins (4*F),
    tiny_margins (1024*|rates.height φ β J| *(|rates.L| *(2*Real.pi)^2))]
    with N hr hN hX' h₁ h₂
  intro b hl hv r j hj t ht
  have ho := hv.1.origin
  obtain ⟨hs,hp,hw⟩ := hX _ (hX'.trans hl)
  have hp' := hp r ho rfl (hs b rfl hv r)
  have hy := hw (hp'.kernel j hj t ht) (one_height (by decide) (hp'.slots j hj t ht).1)
  rw [div_one] at hy
  have hm := b.p.i.length_pos
  have ht' := hf (pow_nonneg (tiny_pos hm).le 759)
    (r.inputs ho hj ht) (r.stationary ho d.moving hj ht) hy
  obtain ⟨hr₁,hr₂⟩ := hr b hl hv r _ hj t ht
  have hr₀ : 0 < r.profile j t := lt_of_lt_of_le (by positivity) hr₁
  apply wick_scalar_cost hN hl hF (by positivity) (abs_nonneg _) h₁ h₂
  rw [variance_source ho hj ht]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by norm_num : (0:ℝ)<8),abs_of_pos hr₀]
  exact add_le_add (mul_le_mul_of_nonneg_left ht' zero_le_two)
    (mul_le_mul (mul_le_mul_of_nonneg_left (raw_cap hv hj ht) (by norm_num))
      hr₂ hr₀.le (by positivity))

end Critical.Shield.Method
