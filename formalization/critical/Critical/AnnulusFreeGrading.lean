import Critical.AnnulusFreeSuppression
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scale separation and the scalar reserve for each Green term.
All exponents in the threshold are uniform in the number of blocks. -/
noncomputable section
namespace Critical.Tangent.GreenSum
open Filter Topology MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 360000

def fee (N : ℝ) := N^(1/50000:ℝ)
def small (N : ℝ) := N^(-1/8:ℝ)

variable {N θ t s K : ℝ}

structure Room (N θ K : ℝ) : Prop where
  positive : 1 ≤ N
  large : 256 ≤ fee N
  covers : K ≤ fee N
  separated : 4 ≤ N^θ
  ratio : (2*Real.exp 1*N^θ)^2 ≤ fee N

theorem eventual_room (K : ℝ) (ht : 0 < θ) (hu : θ ≤ 1/400000) :
    ∀ᶠ N in atTop, Room N θ K := by
  have hn := (tendsto_rpow_atTop (show (0:ℝ)<1/50000 by norm_num)).eventually
    (eventually_ge_atTop (max 256 K))
  have hl := (tendsto_rpow_atTop ht).eventually (eventually_ge_atTop 4)
  have he := (tendsto_rpow_atTop (show 0<1/50000-2*θ by linarith)).eventually
    (eventually_ge_atTop ((2*Real.exp 1)^2))
  filter_upwards [hn,hl,he,eventually_ge_atTop (1:ℝ)] with N h h₁ h₂ h₃
  have hp := zero_lt_one.trans_le h₃
  refine ⟨h₃,(le_max_left _ _).trans h,(le_max_right _ _).trans h,h₁,?_⟩
  rw [mul_pow,← Real.rpow_mul_natCast hp.le]
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hp,fee]
  congr 1
  push_cast
  ring

theorem Room.place (r : Room N θ K) (hp : 0 < t)
    (hl : N^θ/2 ≤ s/t) (hu : s/t ≤ 2*Real.exp 1*N^θ) :
    2*t^2 ≤ s^2 ∧ s^2/t^2 ≤ fee N := by
  have h : 2 ≤ s/t := by linarith only [r.separated,hl]
  refine ⟨?_,?_⟩
  · have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 2
    rw [div_pow] at hh
    exact (le_div_iff₀ (sq_pos_of_pos hp)).mp ((by norm_num : (2:ℝ) ≤ 2^2).trans hh)
  rw [← div_pow]
  exact (pow_le_pow_left₀ (by linarith only [h]) hu 2).trans r.ratio

theorem Room.budget (r : Room N θ K) {H : ℝ} (hh : 0 ≤ H) :
    18*fee N^6*(small N*H) ≤ N^(1/5000:ℝ)*N^(-1/8:ℝ)*H/8 := by
  have h : 256 ≤ fee N := r.large
  have hn := zero_lt_one.trans_le r.positive
  have he : N^(1/5000:ℝ) = fee N^10 := by
    rw [fee,← Real.rpow_mul_natCast hn.le]
    norm_num
  have h₁ : 1 ≤ fee N := by linarith
  have h₄ : 144 ≤ fee N^4 :=
    le_trans (show (144:ℝ) ≤ fee N^1 by rw [pow_one]; linarith)
      (pow_le_pow_right₀ h₁ (by decide))
  rw [he,show (10:ℕ) = 4+6 by decide,pow_add]
  unfold small
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₄ (by positivity))
      (by positivity)) hh) (by norm_num))
  exact le_of_eq (by ring)

end Critical.Tangent.GreenSum
