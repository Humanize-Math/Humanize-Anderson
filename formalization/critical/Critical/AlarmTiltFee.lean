import Critical.AlarmTiltMoment

/-! A mass change of order one with a small fixed coefficient already
suffices. The two-point cost is amplified by at most exp(βN), while
all readings carry the factor exp(-2βN). -/
noncomputable section
namespace Critical.Shield.Method.Tilt
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Shield Shield.Method Shield.Alarm Topology
open scoped FixedMass NNReal ContinuousMap InnerProductSpace
local instance alarmTiltFeeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β N M τ : ℝ} {q : Seed.Plan β} {m : Method q.setup}
  {r : Mesh q.setup N τ}
  {i j : ℕ} {n : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {L B J A : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {ρ : Cutoff} {G : KineticMatrix} {hG : matrixCube G (1/8)} {c x : ℝ}
  {r₁ : Mesh q.setup N (micro L B ρ)}
  {hn : 0 < (⌊ρ.length⌋₊:ℝ)}


open Real

theorem amplitude_nonneg (hβ : 0 < β) (N : ℝ) : 0 ≤ amplitude β N := by
  unfold amplitude
  positivity

theorem fee (hβ : 0 < β) (K : ℝ) :
    ∀ᶠ n : ℝ in atTop, ∀ {V p S t : ℝ}, V ≤ K → 0 ≤ p → p ≤ exp (-180*n) →
      0 ≤ S → S ≤ exp (-2*β*n) → t^2/2 ≤ β*n →
      S * (exp (t^2/2)*sqrt V + 2*amplitude β n*(p + exp (t^2/2)*sqrt p)) ≤ exp (-(β/2)*n) := by
  have he := tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (half_pos hβ))
  filter_upwards [eventually_ge_atTop (0:ℝ),
    tendsto_exp_atTop.eventually (eventually_ge_atTop (1+1/β)),
    he.eventually (eventually_ge_atTop (sqrt K+4))] with n hn h₁ h₂
  intro V p S t hv hp hu hs hS ht
  have ha : amplitude β n ≤ exp (13*n) := by
    change 1 + 1/β ≤ exp n at h₁
    rw [show 13*n = 12*n+n by ring,exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le)
    have h₃ : exp (6*n) ≤ exp (12*n) := exp_le_exp.mpr (by linarith only [hn])
    have h₄ : exp (6*n)*exp (6*n) = exp (12*n) := by
      rw [← exp_add]; congr 1; ring
    unfold amplitude
    rw [mul_right_comm _ (1/β),h₄,mul_add _ 1,mul_one]
    exact add_le_add h₃ le_rfl
  have hroot : sqrt p ≤ exp (-90*n) := by
    rw [sqrt_le_iff]
    refine ⟨(exp_pos _).le,hu.trans_eq ?_⟩
    rw [sq,← exp_add]
    congr 1
    ring
  have hb : p + exp (t^2/2)*sqrt p ≤ 2*(exp (β*n)*exp (-90*n)) := by
    rw [two_mul]
    refine add_le_add (hu.trans ?_) (mul_le_mul (exp_le_exp.mpr ht) hroot
      (sqrt_nonneg _) (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith only [hn,mul_nonneg hβ.le hn]
  have hc : 2*amplitude β n*(p+exp (t^2/2)*sqrt p) ≤ 4*exp (β*n) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)) hb
      (by positivity) (by positivity)).trans ?_
    have h' : exp (13*n)*exp (-90*n) ≤ 1 := by
      rw [← exp_add,exp_le_one_iff]
      linarith only [hn]
    linarith only [mul_le_mul_of_nonneg_right h' (exp_pos (β*n)).le]
  have hd := mul_le_mul (exp_le_exp.mpr ht) (sqrt_le_sqrt hv) (sqrt_nonneg _) (exp_pos _).le
  have hk : sqrt K + 4 ≤ exp (β/2*n) := h₂
  have hm : exp (t^2/2)*sqrt V + 2*amplitude β n*(p + exp (t^2/2)*sqrt p) ≤
      exp (β*n)*exp (β/2*n) := by
    linarith only [hd,hc,mul_le_mul_of_nonneg_left hk (exp_pos (β*n)).le]
  refine (mul_le_mul_of_nonneg_left hm hs).trans
    ((mul_le_mul_of_nonneg_right hS (by positivity : 0 ≤ exp (β*n)*exp (β/2*n))).trans_eq ?_)
  rw [← exp_add,← exp_add]
  congr 1
  ring

theorem tilt_small (p : Record.Point N L) (hβ : 0 < β)
    {d : ℝ} (hd : |p.c-d| ≤ sqrt β) :
    ((p.c-d)/p.g)^2/2 ≤ β*N := by
  have hn := p.i.length_pos.trans_eq p.size.length
  have hs := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs,sq_sqrt hβ.le] at hs
  have hg := pow_le_pow_left₀ zero_le_one p.coupling_scale 2
  rw [one_pow,mul_pow,sq_sqrt hn.le] at hg
  rw [div_pow,div_le_iff₀ (by norm_num : (0:ℝ) < 2),div_le_iff₀ (sq_pos_of_pos p.g_positive)]
  linarith only [hs,hβ,mul_le_mul_of_nonneg_left hg hβ.le]

end Critical.Shield.Method.Tilt

