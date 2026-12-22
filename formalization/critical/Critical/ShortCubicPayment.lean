import Critical.ShortCubicEnvelope

/-! Payment of the transported terms at a scale between the
microscopic start and the last retained cut. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.Tree
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 155000

local instance : OpensMeasurableSpace Pair := inferInstanceAs (OpensMeasurableSpace (UnitTorus × UnitTorus))
local instance : SecondCountableTopology Pair :=
  inferInstanceAs (SecondCountableTopology (UnitTorus × UnitTorus))
variable {G : KineticMatrix} {a : RealAxis.HeatSymbol} {x : ℝ}

open PairHeat

variable {x y d u v t : ℝ} {n : ℕ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V D : ℝ → Ω → UnitTorusOperator}


variable {U W : Ω → UnitTorusOperator}


variable {A B C N K R : ℝ} {z : Record.Box}


def constant (C K R : ℝ) := 1+6*K^2+C*(1+12*K)+C+R*(1+12*K)

theorem jump_budget (hK : 0 ≤ K) (hR : 0 ≤ R) (hn : 1 ≤ N) {k : ℕ} (hk : k ≤ R*N) :
    (k:ℝ)*((1+12*K)*tiny N^2048) ≤ R*(1+12*K)*small N^18 := by
  have hp := zero_lt_one.trans_le hn
  have ht := tiny_pos hp
  have hs := small_pos N
  refine (mul_le_mul_of_nonneg_right hk (by positivity)).trans ?_
  rw [show 2048 = 512 + 64*24 from rfl,pow_add _ 512,tiny_512 hp,
    pow_mul _ 64,tiny_64 hp]
  calc
    _ = R*(1+12*K)*small N^24 := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le (small_le hn) (by decide))
      (by positivity)

theorem settled (hK : 0 ≤ K) (hR : 0 ≤ R) (hC : 0 ≤ C) (hn : 1 ≤ N)
    {k : ℕ} (hk : k ≤ R*N) (ht : Real.exp (u-x) ≤ N⁻¹^3) :
    (1+6*K^2)*scaling 3 u + envelope (bulk C K N) (memory C N u) x +
      (k:ℝ)*((1+12*K)*tiny N^2048)*scaling 3 x ≤
      constant C K R * N^(-(17/8:ℝ)) * scaling 3 x := by
  have hp := zero_lt_one.trans_le hn
  have ht' : Real.exp (u-x) ≤ small N^18 := by
    rw [← small_eight hp,← pow_mul] at ht
    exact ht.trans (pow_le_pow_of_le_one (small_pos N).le (small_le hn) (by decide))
  have hs := small_pos N
  have hx := scaling_pos 3 x
  have hl : scaling 3 u ≤ small N^18 * scaling 3 x := by
    have hh := (pow_le_pow_left₀ (Real.exp_pos _).le ht' 2).trans
      (pow_le_of_le_one (pow_nonneg hs.le 18) (pow_le_one₀ hs.le (small_le hn)) (by decide : (2:ℕ) ≠ 0))
    rw [Real.exp_sub,div_pow] at hh
    exact (div_le_iff₀ hx).mp hh
  have hmem : memory C N u * Real.exp x ≤ C*small N^18 * scaling 3 x := by
    rw [Real.exp_sub,div_le_iff₀ (Real.exp_pos _)] at ht'
    unfold memory
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hC (pow_le_one₀ hs.le (small_le hn))) (Real.exp_pos u).le)
      (Real.exp_pos x).le).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht' hC)
      (Real.exp_pos x).le).trans_eq (by change _ = _ * Real.exp x ^ 2; ring)
  have he : small N^18 ≤ N^(-(17/8:ℝ)) := by
    rw [← tiny_64 hp,← pow_mul,tiny_pow hp]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (show 0 ≤ constant C K R by unfold constant; positivity)) hx.le)
  unfold constant envelope bulk
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+6*K^2 by positivity),
    hmem,mul_le_mul_of_nonneg_right (jump_budget hK hR hn hk) hx.le]

theorem delay (ht : t < 1) :
    ∀ᶠ N in atTop, ∀ {u : ℝ}, Real.exp u ≤ Real.exp (-N) →
      Real.exp (u-(-t*N)) ≤ N⁻¹^3 := by
  have he : Tendsto (fun N => 3*Real.log N/N) atTop (𝓝 0) := by
    simpa only [id_eq,mul_div_assoc,mul_zero] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (3:ℝ)
  filter_upwards [eventually_gt_atTop (0:ℝ),he.eventually (gt_mem_nhds (sub_pos.mpr ht))]
    with N hn hl
  intro u hu
  rw [← Real.exp_log hn,← Real.exp_neg,← Real.exp_nat_mul,Real.exp_log hn,Real.exp_le_exp]
  push_cast
  linarith only [Real.exp_le_exp.mp hu,(div_lt_iff₀ hn).mp (show 3*Real.log N/N < 1-t from hl)]

end Critical.Shield.Alarm.Mass.Force.Mean.Tree
