import PaperAlignment.CommonPhiLocalScaled

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiBornRareFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace LocalSeed

variable {R d K : ℝ}


theorem firing_rate (hR : 0 ≤ R) (hd : 0 < d) :
    ∀ᶠ n : ℝ in atTop, ∀ L ≥ n,
      (2*(R*n)+2)^4*(1026*Real.exp (-(d*L))) ≤ (n⁻¹^8)^2 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(20:ℕ)) d hd).const_mul
    ((2*R+2)^4*1026)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one),
    eventually_ge_atTop (1:ℝ)] with n hn hn'
  rw [Real.rpow_natCast] at hn
  intro L hL
  have hp := zero_lt_one.trans_le hn'
  have he : Real.exp (-(d*L)) ≤ Real.exp (-d*n) := Real.exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left hL hd.le])
  have hr : 2*(R*n)+2 ≤ (2*R+2)*n := by linarith only [hn']
  rw [inv_pow,inv_pow,←one_div,le_div_iff₀ (by positivity)]
  refine le_trans (b:=((2*R+2)*n)^4*(1026*Real.exp (-d*n))*(n^8)^2) ?_ ?_
  · gcongr
  exact le_trans (le_of_eq (by ring)) hn

end LocalSeed
end PhiPlane
end Critical.Shield.Prescribed
