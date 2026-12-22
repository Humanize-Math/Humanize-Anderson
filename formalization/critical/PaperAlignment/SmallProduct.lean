import Critical.AnnulusBallMoment

/-! Appendix T. Conditional tails on a small ball and the associated
product bound. The moment order p and the loss exponent N are real. -/
noncomputable section
namespace Critical.SmallBall
open MeasureTheory ProbabilityTheory Filter Set
set_option maxHeartbeats 480000

variable {α V : Type} [m₀ : MeasurableSpace α] [NormedAddCommGroup V]
  {μ : Measure α} [IsProbabilityMeasure μ] {D : MeasurableSpace α}
  {E : Set α} {n N H κ γ : ℝ}

def Tail (μ : Measure α) (D : MeasurableSpace α) (E : Set α) (t e : ℝ) : Prop :=
  μ.real {x | t < (μ[E.indicator (fun _ => (1:ℝ))|D]) x} ≤ e

theorem Tail.mono {t u e : ℝ} (h : Tail μ D E t e) (htu : t ≤ u) : Tail μ D E u e :=
  (measureReal_mono (fun _ hx => lt_of_le_of_lt htu hx)).trans h

theorem Tail.product (hd : D ≤ m₀) (hE : MeasurableSet[m₀] E) (hn : 0 < n)
    (h : Tail μ D E (n^(-N)) (Real.exp (-H*n)))
    {p : ℝ} (hp : 2 ≤ p) {Z : α → V}
    (hm : Measurable[D] (fun z => ‖Z z‖))
    (hi : Integrable (fun z => ‖Z z‖^p) μ) (hj : Integrable (fun z => ‖Z z‖^(2*p)) μ) :
    (∫ z, ‖E.indicator Z z‖^p ∂μ)^(1/p) ≤
      n^(-N/p)*(∫ z, ‖Z z‖^p ∂μ)^(1/p) +
      Real.exp (-H*n/(2*p))*(∫ z, ‖Z z‖^(2*p) ∂μ)^(1/(2*p)) := by
  letI : MeasurableSpace α := m₀
  have hh : (fun z => ‖E.indicator Z z‖) = E.indicator (fun z => ‖Z z‖) := by
    funext z
    by_cases hz : z ∈ E <;> simp [hz]
  have hs := rare_ball_condExp (Y:=fun z => ‖Z z‖) hd hE hp (Real.rpow_nonneg hn.le (-N))
    (.of_forall fun _ => norm_nonneg _) hm hi hj h
  rw [← hh,← Real.rpow_mul hn.le,← Real.exp_mul,mul_one_div,mul_one_div] at hs
  exact hs

def joint (μ : Measure α) (D : MeasurableSpace α) (E : Set α) (n κ H : ℝ) : Prop :=
  ∀ X, MeasurableSet[D] X →
    μ.real (E ∩ X) ≤ Real.exp (-κ*n)*μ.real X+Real.exp (-H*n)

def rate (κ : ℝ) := min (κ/2) (1/2)
theorem rate_pos (hk : 0 < κ) : 0 < rate κ := lt_min (by positivity) (by norm_num)

theorem tail_of_joint (hd : D ≤ m₀) (hE : MeasurableSet[m₀] E) (hn : 0 ≤ n)
    (hg : 2*γ ≤ κ) (hg' : γ ≤ 1/2) (hL : 1 ≤ γ*n)
    (h : joint μ D E n κ (H+1)) :
    Tail μ D E (Real.exp (-γ*n)) (Real.exp (-H*n)) := by
  letI : MeasurableSpace α := m₀
  let δ := Real.exp (-γ*n)
  let X := {z | δ < (μ[E.indicator (fun _ => (1:ℝ))|D]) z}
  obtain ⟨hx,hp⟩ := Shield.Alarm.OffBall.conditional (μ:=μ) (a:=δ) hd hE
  have hu := h X hx
  rw [Set.inter_comm] at hu
  change δ*μ.real X ≤ μ.real (X ∩ E) at hp
  have h₀ : 2*Real.exp (-κ*n) ≤ δ := by
    have hh : 2 ≤ Real.exp (γ*n) := by linarith only [hL,Real.add_one_le_exp (γ*n)]
    refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hg hn])
  have h₁ : 2*Real.exp (-(H+1)*n) ≤ δ*Real.exp (-H*n) := by
    have hh : 2 ≤ Real.exp (γ*n) := by linarith only [hL,Real.add_one_le_exp (γ*n)]
    refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans ?_
    unfold δ
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hg' hn]
  have h₂ := mul_le_mul_of_nonneg_right h₀ (show 0 ≤ μ.real X from measureReal_nonneg)
  change μ.real X ≤ Real.exp (-H*n)
  exact le_of_mul_le_mul_left (by linarith only [hp,hu,h₁,h₂]) (show 0 < δ from Real.exp_pos _)

theorem exp_to_power (hg : 0 < γ) (N : ℝ) :
    ∀ᶠ n in atTop, Real.exp (-γ*n) ≤ n^(-N) := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero N γ hg
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℝ)]
    with n hs hn
  rw [Real.rpow_neg hn.le,← one_div,le_div_iff₀ (by positivity),mul_comm]
  exact hs.le

end Critical.SmallBall
