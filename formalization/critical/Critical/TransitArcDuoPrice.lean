import Critical.TransitArcSourceRate
import Critical.TangentFlowSpaceAccept

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Origin
set_option maxHeartbeats 320000

variable {N σ : ℝ}

def duoScale (N σ : ℝ) := Origin.root N^10*σ

theorem Wide.duo (h : Wide N) (hs : 0 ≤ σ) :
    allowanceScale N * (1/Real.sqrt N) * duoScale N σ /4000257 ≤
      tangentSize (Origin.root N) σ/(512*(1+Stay.traceMass)) := by
  obtain ⟨hn,hc,ht⟩ := h
  have hp := zero_lt_one.trans_le hn
  let H := Origin.root N
  have hh : 1 ≤ H := by unfold H; linarith only [hc]
  have hh' := zero_lt_one.trans_le hh
  have hw : allowanceScale N ≤ H :=
    Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have he : Real.sqrt N = H^50 := by
    rw [Real.sqrt_eq_rpow]
    unfold H Origin.root
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have hd : 512*(1+Stay.traceMass) ≤ 3*H := by unfold H; linarith only [hc,ht]
  have hm := Stay.traceMass_nonneg
  have hy : 0 < 512*(1+Stay.traceMass) := by positivity
  rw [le_div_iff₀ hy,he]
  change allowanceScale N*(1/H^50)*(H^10*σ)/4000257*(512*(1+Stay.traceMass)) ≤ σ/H^30
  have hl : 0 < allowanceScale N := by unfold allowanceScale; positivity
  refine le_trans (b:=H*(1/H^50)*(H^10*σ)/4000257*(3*H)) (by gcongr) ?_
  refine le_trans (b:=σ/H^38) ?_ (div_le_div_of_nonneg_left hs (by positivity)
    (pow_le_pow_right₀ hh (by decide)))
  have he' : H*(1/H^50)*(H^10*σ)/4000257*(3*H) = (3/4000257)*(σ/H^38) := by
    field_simp
    ring
  rw [he']
  exact mul_le_of_le_one_left (by positivity) (by norm_num)

end Critical.Tangent.Cubic.Feed
