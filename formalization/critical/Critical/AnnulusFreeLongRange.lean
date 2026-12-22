import Critical.AnnulusFreeTailCost

noncomputable section
namespace Critical.Tangent.FreeSum.View
open MeasureTheory Metric FixedMass Finset PAM4D
open scoped ENNReal FixedMass
local instance whirlLongRangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} [NeZero n] {N θ ℓ B R H κ : ℝ} {v : View n N θ}
local notation "t₀" => 1/(n:ℝ)
local notation "S" => UnitTorus × UnitTorus
local notation "K" => UnitTorusOperator


def LongRange (v : View n N θ) (μ : Measure Ω) (F : Ω → K) (M H : ℝ) : Prop :=
  ∃ (κ : ℝ) (hκ : 0 < κ) (B p : ℝ),
    0 ≤ B ∧ p+7 ≤ κ*M ∧ decayVolume hκ * columnMass * B ≤ N^p*H ∧
    ∀ t : S, (M*Real.log N) * (1/(n:ℝ)) < dist t.1 t.2 →
      eLpNorm (fun z => (v.kernel (F z) t).re) 128 μ ≤
        ENNReal.ofReal (B / (1/(n:ℝ))^6 *
          Real.exp (-(2*κ)*(dist t.1 t.2 / (1/(n:ℝ)))))

private theorem toll (M p : ℝ) (hn : 1 ≤ N) (hh : 0 ≤ H)
    (h : p+7 ≤ κ*M) (he : B ≤ N^p*H) :
    B * Real.exp (-κ*(M*Real.log N)) ≤ H / N^7 := by
  have hp := zero_lt_one.trans_le hn
  have he' : Real.exp (-κ*(M*Real.log N)) ≤ (N^p)⁻¹*(N^7)⁻¹ := by
    rw [Real.rpow_def_of_pos hp,show N^7 = Real.exp (7*Real.log N) by
      rw [show (7:ℝ) = (↑(7:ℕ) : ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hp],
      ← Real.exp_neg,← Real.exp_neg,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right h (Real.log_nonneg hn)]
  refine (mul_le_mul he he' (Real.exp_pos _).le (by positivity)).trans_eq ?_
  have h₀ : 0 < N^p := by positivity
  field_simp
  ring

theorem LongRange.exterior {F : Ω → K} {M C : ℝ}
    (h : v.LongRange μ F M H)
    (hn : 64 ≤ N) (ht : θ ≤ 1/100000000) (hp : Price N θ C)
    (hu : (n:ℝ)*v.w ≤ 2*Real.exp 1*N^θ) (hh : 0 ≤ H) :
    v.Exterior μ F (M*Real.log N)
      ((N^(1/5000:ℝ)*N^(-1/8:ℝ)*H/8/2)/(2+4*v.envelope)) := by
  obtain ⟨κ,hκ,B,p,hB,hp',he,hf⟩ := h
  have hN := hp.positive
  have hk : 1 ≤ N := by linarith
  have hc : (n:ℝ)*v.w ≤ 8*N^θ := by
    refine hu.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h₀ : Real.exp ((1:ℝ)/2) ≤ 2 := by
      rw [show (1:ℝ)/2 = -(-(1/2)) by ring,Real.exp_neg,inv_eq_one_div,div_le_iff₀ (by positivity)]
      linarith only [Real.add_one_le_exp (-(1:ℝ)/2)]
    have he := pow_le_pow_left₀ (Real.exp_pos _).le h₀ 2
    rw [sq,←Real.exp_add,add_halves] at he
    linarith only [he]
  have hs : 8 ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) hN.le]
    linarith
  have ht' : N^θ ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hk (by linarith only [ht])
  have hw : (n:ℝ)*v.w ≤ N :=
    hc.trans ((mul_le_mul hs ht' (by positivity) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hN.le))
  exact exterior_exp hκ hn hh hB (v.envelope_limit hn ht hp hu)
    hw (toll M p hk hh hp' he) hf

end Critical.Tangent.FreeSum.View
