import PaperAlignment.CommonPhiMicroIntegral

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiMicroScaleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace Micro
variable {U V P : UnitTorusOperator} {A : Hamiltonian}
  {δ c t M : ℝ} {e : UnitTorusL2} {x u v : UnitTorusDomain}


variable {a b d l B E : ℝ}

/-- The cap is used at both sides of the same mesh point. -/
theorem cap_scale (ht : 0 < t) (hc : 0 < c)
    (h : |t*((c*c)⁻¹*(a-c))| ≤ E) : |t*(a-c)| ≤ c^2*E := by
  rw [mul_left_comm,abs_mul,abs_inv,abs_of_pos (mul_pos hc hc),inv_mul_le_iff₀
    (mul_pos hc hc),←sq] at h
  exact h

theorem step_bound (ht : 0 < t) (hd : 0 < δ) (hm : 0 ≤ M) (hc : 0 < c)
    (ha : |t*(a-c)| ≤ c^2*E) (hb : |t*(b-c)| ≤ c^2*E)
    (h : δ*c^2*l ≤ (δ+4*M)*c^2*d + (2*δ+8*M)*(a-c) - (2*δ+4*M)*(b-c))
    (hd' : t*d ≤ B) :
    t*l ≤ (1+4*M/δ)*B + (4+12*M/δ)*E := by
  apply le_of_mul_le_mul_left _ (mul_pos hd (sq_pos_of_pos hc))
  have hi := mul_le_mul_of_nonneg_left (abs_le.mp ha).2
    (by positivity : 0 ≤ 2*δ+8*M)
  have hj := mul_le_mul_of_nonneg_left (abs_le.mp hb).1
    (by positivity : 0 ≤ 2*δ+4*M)
  have hk := mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ (δ+4*M)*c^2)
  refine le_trans (b:=((δ+4*M)*c^2*B + (4*δ+12*M)*c^2*E)) ?_ ?_
  · linarith only [hi,hj,hk,mul_le_mul_of_nonneg_left h ht.le]
  · apply le_of_eq
    field_simp
    <;> ring

theorem second_bound (ht : 0 < t) (hd : 0 < δ) (hc : 0 < c) (hu : c ≤ t)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (ha : |t*(a-c)| ≤ c^2*E)
    (h : δ*l ≤ δ*c^2+(t+2*δ*c)*(a-c)+t*c^2*d)
    (hd' : t*d ≤ B) :
    l/t^2 ≤ 1 + ((1+2*δ)*E+B)/δ := by
  have hh : (t+2*δ*c)*(a-c) ≤ (1+2*δ)*(c^2*E) := by
    refine le_trans (b:=(t+2*δ*c)*|a-c|) (mul_le_mul_of_nonneg_left (le_abs_self _)
      (by positivity)) ?_
    have he := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 1+2*δ)
    rw [abs_mul,abs_of_pos ht,←mul_assoc] at he
    exact (mul_le_mul_of_nonneg_right (by
      linarith only [mul_le_mul_of_nonneg_left hu hd.le] : t+2*δ*c ≤ (1+2*δ)*t)
      (abs_nonneg _)).trans he
  rw [div_le_iff₀ (sq_pos_of_pos ht)]
  apply le_of_mul_le_mul_left _ hd
  refine le_trans (b:= (δ + (1+2*δ)*E+B)*c^2) ?_ ?_
  · linarith only [hh,h,mul_le_mul_of_nonneg_left hd' (sq_nonneg c)]
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hu 2)
      (by positivity : 0 ≤ δ + (1+2*δ)*E+B)).trans_eq ?_
    field_simp
    <;> ring

end Micro
end PhiPlane
end Critical.Shield.Prescribed
