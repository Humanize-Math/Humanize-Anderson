import Critical.CollarParameters

/-! Variance and displacement constraints are simultaneous on all
layers. All tube widths disappear from the score stability condition. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology Shield Seed ScoreNoise
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 570000

variable {β N n L B : ℝ} {q : Plan β} (m : Method q.setup)
  (φ : UnitTorusMollifier) (i : Cutoff) (r : Mesh q.setup N (micro L B i))
  (j : ℕ)
namespace Constants
variable {m} {J : ℝ} (p : Constants m J)

def tuned (n : ℝ) : Prop :=
  ∀ (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t),
    let x := p.pars hn ht
    x.rate*t*(x.operatorRate*slide n) ≤ 1/32 ∧
    ∀ N : ℝ, N ≤ 2*n → 2*(x.variance:ℝ)+100*N+1 ≤ n^8

theorem tuning : ∀ᶠ n in atTop, p.tuned n := by
  let a := (p.pars (n := 1) le_rfl (t := 1) zero_lt_one).rate
  let C := p.C + 16*a^2*p.C^9
  filter_upwards [eventually_ge_atTop (32*(a*p.C)),eventually_ge_atTop (2*C+201)] with n ha hc
  intro hn t ht x
  have hn' := zero_lt_one.trans_le hn
  constructor
  · have hs : x.rate*t*(x.operatorRate*slide n) = a*p.C/(n^8) := by
      change a*t*((p.pars hn ht).operatorRate*_) = _
      rw [p.operator_rate,slide]
      field_simp
      ring
    rw [hs,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [ha,le_self_pow₀ hn (show 8 ≠ (0:ℕ) by decide)]
  intro N hN
  change 2*(C*n^7)+100*N+1 ≤ n^8
  have hh : n ≤ n^7 := le_self_pow₀ hn (by decide)
  linarith only [hN,hh,hn,mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ n^7)]

theorem slide_ok (hn : 1 ≤ n) : slide n * n^8 ≤ 1 := by
  have hh := zero_lt_one.trans_le hn
  rw [slide,inv_mul_cancel₀ (by positivity)]

end Constants
end Critical.Collar
