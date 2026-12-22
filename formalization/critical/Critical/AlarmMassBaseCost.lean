import Critical.AlarmMassScaleCost
import Critical.AlarmMassBase

/-! A logarithmic completion radius suffices at the initial scale.
The packing factor then loses four powers of log and the covariance
tail costs the inverse square of the macroscopic length. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {i : Cutoff} {L B N A c D δ κ : ℝ}

def allowanceBase (δ κ A D : ℝ) :=
  2*(greenCost δ κ 1 ^ 2 * noiseConstant A D)*(2*(96/κ)+1)^4 +
    4*(4*greenCost δ κ 1)*baseError δ κ * packing (κ/3/16)

def logWindow (κ n : ℝ) := 96/κ*Real.log n

theorem window_exp {n : ℝ} (hk : 0 < κ) (hn : 0 < n) :
    n^2 * Real.exp (-(κ/3/16)*logWindow κ n) = 1 := by
  rw [show -(κ/3/16)*logWindow κ n = -(Real.log n + Real.log n)
    by unfold logWindow; field_simp; ring,Real.exp_neg,Real.exp_add,
    Real.exp_log hn,sq,mul_inv_cancel₀ (mul_pos hn hn).ne']

theorem base_bound (hd : 0 < δ) (hk : 0 < κ)
    (hl : 0 ≤ L) (hb : 0 < B) (hD : 0 ≤ D)
    (hi : i.strength ≤ 2*Real.pi) (hlog : 1 ≤ Real.log i.length)
    (hc : |c-1| *i.ε^2*Real.sqrt i.length ≤ A) :
    i.length^2 * baseCost δ κ (Real.sqrt (micro L B i)) (logWindow κ i.length) i c D ≤
      allowanceBase δ κ A D * (Real.log i.length)^4 := by
  let n := i.length
  let w := Real.sqrt (micro L B i)
  let H := logWindow κ n
  let M := baseMoment δ κ w i c D
  let F := 4*(4*greenCost δ κ 1)*baseError δ κ * packing (κ/3/16)
  have he : n^2 * M ≤ greenCost δ κ 1 ^ 2 * noiseConstant A D := by
    unfold M baseMoment
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (noise_bound hl hb hD hi hc) (sq_nonneg _)
  have hu : 2*H+1 ≤ (2*(96/κ)+1)*Real.log n := by
    unfold H logWindow n
    linarith only [hlog]
  have hn := i.length_pos
  have hh : 0 ≤ H := mul_nonneg (by positivity) (zero_le_one.trans hlog)
  have hM : 0 ≤ M := mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
    (noisePrice_nonneg i (c-1) D))
  have hg := greenCost_nonneg hd κ 1
  have hr := remote_nonneg hd κ 1
  have hs := packing_nonneg (κ/3/16)
  have hf : 0 ≤ F := by unfold F baseError; positivity
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left he zero_le_two)
    (pow_le_pow_left₀ (by positivity) hu 4) (by positivity)
    (mul_nonneg zero_le_two ((mul_nonneg (sq_nonneg _) hM).trans he))
  have h₂ := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 4) hlog) hf
  have heq : i.length^2 * baseCost δ κ w H i c D =
      2*(n^2*M)*(2*H+1)^4 + F := by
    have hu : F = F * (n^2 * Real.exp (-(κ/3/16)*H)) := by
      rw [window_exp hk hn,mul_one]
    rw [hu]
    unfold baseCost regionalCost F M n
    ring
  rw [heq]
  refine (add_le_add h₁ (by simpa only [mul_one] using h₂ :
    F ≤ F*(Real.log i.length)^4)).trans_eq ?_
  unfold F n allowanceBase
  ring

def initialConstant (B δ κ A D : ℝ) :=
  4*(clipConstant B+allowanceBase δ κ A D)+(2*Real.pi)^2

theorem base_charge {n Q α K : ℝ} {l : ℕ} (hn : 1 ≤ n) (hlog : 1 ≤ Real.log n)
    (hs : 0 ≤ α) (hα : α ≤ 2*Real.pi) (hp : n^2 * Q ≤ clipConstant B)
    (he : n^2 * N ≤ allowanceBase δ κ A D * (Real.log n)^4)
    (hQ : 0 ≤ Q) (hN : 0 ≤ N)
    (hK : initialConstant B δ κ A D ≤ K) (hl : 4 ≤ l) :
    (1+1/Real.sqrt n)*(2*Q+2*N)+(1/Real.sqrt n)^2*(α^2/n) ≤
      (1/Real.sqrt n)*(rate K l n/n) := by
  have hn' := zero_lt_one.trans_le hn
  have hh : 1/Real.sqrt n ≤ 1 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hn'),one_mul]
    exact Real.one_le_sqrt.mpr hn
  have hc : 0 ≤ clipConstant B := by unfold clipConstant; positivity
  have ha := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 4) hlog) hc
  have hb := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 4) hlog)
    (sq_nonneg (2*Real.pi))
  have hd : n^2 * ((1+1/Real.sqrt n)*(2*Q+2*N)) ≤ n^2 * (2*(2*Q+2*N)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by linarith only [hh]) (by positivity)) (sq_nonneg _)
  have hN' := mul_nonneg (sq_nonneg n) hN
  have hu : 0 ≤ allowanceBase δ κ A D :=
    nonneg_of_mul_nonneg_left (hN'.trans he) (pow_pos (zero_lt_one.trans_le hlog) 4)
  have hk : 0 ≤ initialConstant B δ κ A D := by unfold initialConstant; positivity
  have he' := mul_le_mul hK (pow_le_pow_right₀ hlog hl) (by positivity)
    (hk.trans hK)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn')
  rw [mul_add,show n^2*((1/Real.sqrt n)^2*(α^2/n)) = α^2 by
    rw [div_pow,one_pow,Real.sq_sqrt hn'.le]; field_simp; ring,
    show n^2*(1/Real.sqrt n*(rate K l n/n)) = K*(Real.log n)^l by
      rw [rate,← Real.sqrt_eq_rpow]
      have h := Real.sqrt_pos.mpr hn'
      field_simp
      rw [← mul_assoc (Real.sqrt n) (Real.sqrt n) n,← sq,Real.sq_sqrt hn'.le]
      ring]
  refine le_trans ?_ he'
  unfold initialConstant
  linarith only [hd,hp,he,ha,hb,pow_le_pow_left₀ hs hα 2]

end Critical.Shield.Alarm.Mass
