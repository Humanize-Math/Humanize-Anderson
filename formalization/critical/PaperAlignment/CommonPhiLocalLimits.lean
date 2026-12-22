import PaperAlignment.CommonPhiLocalScaled

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLocalLimitsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace LocalSeed

variable {R d K : ℝ}

/-- The fourth power comes from the number of cells meeting the
detector balls. Any fixed multiple of this polynomial is absorbed. -/
theorem absorb (hR : 0 ≤ R) (hd : 0 < d) (hK : 0 ≤ K) :
    ∀ᶠ n : ℝ in atTop, ∀ L ≥ n, ∀ Q : ℝ, 1 ≤ 2*n*Q →
      K*n*((2*(R*n)+2)^4*(1026*Real.exp (-(d*L)))) ≤ Q := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(6:ℕ)) d hd).const_mul
    (2*K*(2*R+2)^4*1026)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one),
    eventually_ge_atTop (1:ℝ)] with n hn hn'
  rw [Real.rpow_natCast] at hn
  intro L hL Q hQ
  have hp := zero_lt_one.trans_le hn'
  apply le_of_mul_le_mul_left _ (show 0 < 2*n by positivity)
  have he : Real.exp (-(d*L)) ≤ Real.exp (-d*n) := Real.exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left hL hd.le])
  have hr : 2*(R*n)+2 ≤ (2*R+2)*n := by linarith only [hn']
  refine le_trans (b:=2*n*(K*n*(((2*R+2)*n)^4*(1026*Real.exp (-d*n))))) ?_ ?_
  · gcongr
  exact le_trans (le_of_eq (by ring)) (hn.trans hQ)

end LocalSeed
end PhiPlane
end Critical.Shield.Prescribed
