import Critical.ClockWickBalance

/-! The cutoff controls the lattice mesh, number of interfaces and the terminal value. -/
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




namespace WickPrefix



theorem balance_clock (hβ : 0 < β) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → b.p.Origin W φ L B →
      ∀ r : b.Retained, r.k * (2000000000000/N^4) ≤ 1/(N^(1/16:ℝ))^23 ∧
        ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
          radiusTime t*2 ≤ N⁻¹^4 ∧ radiusTime t ≤ N⁻¹ := by
  have he := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4:ℝ) β hβ
  filter_upwards [he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    eventually_ge_atTop (2000000000000*q.setup.loss.K),eventually_ge_atTop (1:ℝ)]
    with N h h₁ hn
  intro b ha ho r
  change N^(4:ℝ)*Real.exp (-β*N) < 1/2 at h
  have hp := zero_lt_one.trans_le hn
  constructor
  · have hk : (r.k:ℝ) ≤ q.setup.loss.K*N := by
      have hh : (r.k:ℝ) ≤ b.p.r.k := Nat.cast_le.mpr (r.prior.trans b.inside.le)
      exact hh.trans (b.p.r.count.trans
        (mul_le_mul_of_nonneg_left (ho.start.low.trans_eq ha) q.setup.loss.pos.le))
    calc
      _ ≤ q.setup.loss.K*N*(2000000000000/N^4) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ ≤ 1/N^2 := by
        rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ N^3)]
      _ ≤ _ := by
        apply one_div_le_one_div_of_le (by positivity)
        rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  intro j hj t ht
  have hh : radiusTime t ≤ Real.exp (-β*N) := by
    refine (r.smooth_times hj ht).2.trans
      ((b.p.r.last (j+1) ((hj.trans r.prior).trans_lt b.inside)).trans
        (Real.exp_le_exp.mpr ?_))
    linarith only [mul_le_mul_of_nonneg_left (ha.symm.le.trans ho.high) hβ.le]
  have hw : radiusTime t*2 ≤ N⁻¹^4 := by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h
    rw [inv_pow,← one_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ N^4),h]
  exact ⟨hw,(by linarith only [hw,Mass.pos t] : radiusTime t ≤ N⁻¹^4).trans
    (by simpa using pow_le_pow_of_le_one (by positivity : 0 ≤ N⁻¹) (inv_le_one_of_one_le₀ hn) (by decide : 1 ≤ 4))⟩

theorem balance_small {C D : ℝ} :
    ∀ᶠ N in atTop, ∀ {a p g : ℝ}, |a| ≤ C/N → 0 < p → p ≤ D/N → 1/2 ≤ g →
      |a+κ*(p/g)| ≤ 1/1000000000000 := by
  filter_upwards [eventually_ge_atTop (1000000000000*(C+2*D)),eventually_gt_atTop (0:ℝ)]
    with N h hn
  intro a p g ha hp hd hg
  have hg' : 0 < g := by linarith only [hg]
  have h₀ : p/g ≤ 2*p := by
    rw [div_le_iff₀ hg']
    linarith only [mul_le_mul_of_nonneg_left hg hp.le]
  have h₁ : (C+2*D)/N ≤ 1/1000000000000 := by rw [div_le_iff₀ hn]; linarith only [h]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos κ_pos,abs_of_pos (div_pos hp hg')]
  rw [add_div,mul_div_assoc] at h₁
  linarith only [ha,hd,h₀,h₁,mul_le_of_le_one_left (by positivity : 0 ≤ p/g) κ_le]

end WickPrefix
end Critical.Shield.Method
