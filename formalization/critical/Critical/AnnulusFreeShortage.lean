import Critical.AnnulusFreeWindow
import Critical.AnnulusFreePrimitive

/-! The retained readings cost a logarithmic fourth power before redistribution.
The factor below leaves two powers of the allowance for local gradients. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open Real Filter Topology
set_option maxHeartbeats 420000

def cellPrice (N M : ℝ) := (2*(|M*Real.log N|+1))^4

def localCap (N θ : ℝ) := N^(θ/512)

structure Shortage (N θ M : ℝ) : Prop where
  large : 1 ≤ N
  scale : 1 ≤ Real.log N
  low : 1 ≤ localCap N θ
  square : 2*localCap N θ^2 ≤ allowance N θ
  budget : 4*(1+Turn.stop)*cellPrice N M ≤ localCap N θ
  cash : 4*cellPrice N M ≤ allowance N θ

theorem shortage (M : ℝ) {θ : ℝ} (ht : 0 < θ) :
    ∀ᶠ N in atTop, Shortage N θ M := by
  let D := 2*(|M|+1)
  have hd : 0 < D := by unfold D; positivity
  have he := Turn.stop_nonneg
  have h₁ := (isLittleO_log_rpow_atTop (show 0 < θ/4096 by positivity)).tendsto_div_nhds_zero.eventually
    (ge_mem_nhds (show (0:ℝ)<1 by norm_num))
  have h₂ := (tendsto_rpow_atTop (show 0 < θ/1024 by positivity)).eventually
    (eventually_ge_atTop (4*(1+Turn.stop)*D^4))
  filter_upwards [h₁,h₂,(tendsto_rpow_atTop (show 0 < θ/512 by positivity)).eventually
    (eventually_ge_atTop 2),eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop 1)] with N hl hb hK hn hs
  have hN := zero_lt_one.trans_le hn
  have hlog : Real.log N ≤ N^(θ/4096) := by
    simpa only [one_mul] using (div_le_iff₀ (show 0 < N^(θ/4096) by positivity)).mp hl
  have hu : 2*(|M*Real.log N|+1) ≤ D*N^(θ/4096) := by
    unfold D
    rw [abs_mul,abs_of_nonneg (zero_le_one.trans hs)]
    linarith only [mul_le_mul_of_nonneg_left hlog (abs_nonneg M),hlog,hs]
  have hk : 1 ≤ localCap N θ := le_trans (by norm_num : (1:ℝ) ≤ 2) hK
  have hq : allowance N θ = localCap N θ^4 := by
    unfold allowance localCap
    rw [← Real.rpow_mul_natCast hN.le]
    congr 1; push_cast; ring
  have hg : 2*localCap N θ^2 ≤ allowance N θ := by
    rw [hq,show 4=2+2 from rfl,pow_add]
    exact mul_le_mul_of_nonneg_right (hK.trans (le_self_pow₀ hk (by decide : (2:ℕ) ≠ 0)))
      (sq_nonneg _)
  have hp : 4*(1+Turn.stop)*cellPrice N M ≤ localCap N θ := by
    calc
      _ ≤ 4*(1+Turn.stop)*(D*N^(θ/4096))^4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 4) (by positivity)
      _ = 4*(1+Turn.stop)*D^4 * (N^(θ/4096))^4 := by ring
      _ ≤ N^(θ/1024) * (N^(θ/4096))^4 :=
        mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := by
        unfold localCap
        rw [← Real.rpow_mul_natCast hN.le,← Real.rpow_add hN]
        congr 1; push_cast; ring
  refine ⟨hn,hs,hk,hg,hp,?_⟩
  have ha : 0 ≤ cellPrice N M := by unfold cellPrice; positivity
  refine (mul_le_mul_of_nonneg_right (show 4 ≤ 4*(1+Turn.stop) by linarith only [he]) ha).trans
    (hp.trans ?_)
  rw [hq]
  exact le_self_pow₀ hk (by decide)

end Critical.Tangent.FreeSum
