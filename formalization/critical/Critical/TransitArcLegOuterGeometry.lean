import Critical.TransitArcLegOuterLift

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass
open Shield.Alarm.OffBall.Source
set_option maxHeartbeats 260000

variable {γ κ ρ w R N ξ C α : ℝ} {x y z p q : UnitTorus}


structure OuterScale (γ β α K ξ C N : ℝ) : Prop where
  positive : 0 < α
  space : 12*α ≤ γ
  base : 12*α ≤ β
  large : 1 ≤ N
  cost : 2 ≤ C
  price : K * N^(ξ/256) ≤ N^(ξ/2/64)
  cheap : 2*K ≤ N
  distant : 24 ≤ legLimit (ξ/2) N
  smaller : 2*legLimit (ξ/4) N ≤ legLimit (ξ/2) N

variable {β K : ℝ}

theorem outer_scales (hg : 0 < γ) (hb : 0 < β) (hx : 0 < ξ) (K : ℝ) :
    ∃ α₀ > (0:ℝ), ∀ α, 0 < α → α ≤ α₀ → ∀ C, 2 ≤ C →
      ∀ᶠ N in atTop, OuterScale γ β α K ξ C N := by
  refine ⟨min γ β / 12, by positivity, ?_⟩
  intro α ha hα C hc
  have hp := tendsto_rpow_atTop (show 0 < ξ/256 by positivity)
  have h₀ : Tendsto (legLimit (ξ/4)) atTop atTop :=
    tendsto_rpow_atTop (show 0 < ξ/4/16 by positivity)
  have h₁ : Tendsto (legLimit (ξ/2)) atTop atTop :=
    tendsto_rpow_atTop (show 0 < ξ/2/16 by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*K),
    hp.eventually (eventually_ge_atTop K),h₀.eventually (eventually_ge_atTop 2),
    h₁.eventually (eventually_ge_atTop 24)] with N hn hk he h₂ h₃
  have hh := zero_lt_one.trans_le hn
  refine ⟨ha,by linarith only [hα,min_le_left γ β],by linarith only [hα,min_le_right γ β],
    hn,hc,?_,hk,h₃,?_⟩
  · have hy : N^(ξ/256) * N^(ξ/256) = N^(ξ/2/64) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    exact (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq hy
  have hy : legLimit (ξ/4) N * legLimit (ξ/4) N = legLimit (ξ/2) N := by
    unfold legLimit
    rw [← Real.rpow_add hh]; congr 1; ring
  exact (mul_le_mul_of_nonneg_right h₂ (by linarith only [h₂])).trans_eq hy

theorem OuterScale.far (e : OuterScale γ β α K ξ C N) (hR : 24*w ≤ R) (hw : 0 < w)
    (hp : dist p x ≤ w) (hd : ¬ (dist z x ≤ R/8 ∧ dist q z ≤ R/12)) :
    edge γ w p z * edge β w z q ≤ Real.exp (-α*(R/w)) := by
  unfold edge
  rw [← Real.exp_add,Real.exp_le_exp]
  have he : R ≤ 12*(dist p z+dist z q) := by
    by_contra! h
    apply hd
    rw [dist_comm q z]
    constructor <;> linarith only [h,hp,hR,dist_nonneg (x:=p) (y:=z),dist_nonneg (x:=z) (y:=q),
      dist_triangle z p x,dist_comm p z]
  simp only [← mul_div_assoc,← add_div]
  rw [div_le_div_iff_of_pos_right hw]
  linarith only [mul_le_mul_of_nonneg_left he e.positive.le,
    mul_le_mul_of_nonneg_right e.space (dist_nonneg (x:=p) (y:=z)),
    mul_le_mul_of_nonneg_right e.base (dist_nonneg (x:=z) (y:=q))]

theorem OuterScale.far_cost (e : OuterScale γ β α K ξ C N)
    (hw : 0 < w) (hR : legLimit (ξ/2) N*w ≤ R) (hp : dist p x ≤ w)
    (hd : ¬ (dist z x ≤ R/8 ∧ dist q z ≤ R/12))
    {A : ℝ} (ha : 0 ≤ A) :
    edge γ w p z * (2*(A*(N*edge β w z q))) ≤ 2*(A*(N^C*Real.exp (-α*(R/w))+w^8)/N) := by
  have hn := zero_lt_one.trans_le e.large
  have hh := e.far ((mul_le_mul_of_nonneg_right e.distant hw.le).trans hR) hw hp hd
  have hu : N*N ≤ N^C := by
    simpa [sq] using Real.rpow_le_rpow_of_exponent_le e.large e.cost
  rw [mul_left_comm _ 2,mul_left_comm _ A,mul_left_comm _ N]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [le_div_iff₀ hn,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [mul_right_comm]
  exact le_add_of_le_of_nonneg (mul_le_mul hu hh
    (by unfold edge; positivity) (by positivity)) (by positivity)

end Critical.LinearFlow.Meter
