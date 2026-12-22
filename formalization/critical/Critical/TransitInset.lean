import Critical.RadialInterior
import Critical.CapReady

/-! A succeeding successful sweep insulates the preceding measurement
from the clipping threshold. This applies in particular at launch. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Set Shooting
open scoped FixedMass
local instance transitInsetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000

theorem Cap.Bridge.inset {B u v : ℝ} (h : Bridge B u v) (hb : 0 < B) (hv : |v| ≤ B) :
    |u| ≤ 17/20*B := by
  obtain ⟨x,y,A,J,R,⟨r,z,hr,_,hz,hx⟩,ha,hj,he,rfl⟩ := h
  have heq := Shield.Method.MeanPath.clip_small hb hv
  rw [heq] at hv
  have hR := he.resolve_right (by linarith only [hv,hb])
  have hx' : |x| ≤ 3/20*B := by
    by_contra! hh
    have hu : 0 < |x|-A/2-J := by linarith only [hh,hb,hj]
    linarith only [ha.growth,hv,mul_le_mul_of_nonneg_right hR hu.le,hh,hj]
  have hu := abs_sub_abs_le_abs_sub (r*u) z
  rw [abs_sub_comm (r*u),abs_mul,abs_of_pos (by linarith only [hr] : 0 < r)] at hu
  have hw := abs_sub_abs_le_abs_sub z x
  rw [abs_sub_comm z x] at hw
  linarith only [hx',hz,hx,hu,hw,mul_le_mul_of_nonneg_right hr (abs_nonneg u)]

namespace Trajectory.Plan
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier} {p : Plan} {b : MassBox φ}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)} {i : Cutoff}

theorem History.inset (h : p.History b W i)
    (hs : 100*b.B ≤ b.value W i (b.ends i).1 ∧ 100*b.B ≤ -b.value W i (b.ends i).2)
    {n : ℕ} (hn : n < p.k) : |p.F n p.base| ≤ 17/20*p.B := by
  have hc := p.conditions b W i h.motion hs
  obtain ⟨r,hl,hr⟩ := h.step n hn _ (hc.strips.admissible n hn.le)
  have he := hc.inside n hn.le
  exact (r.bridge hc.pos he hl (hr _ he).some).inset hc.pos ((p.safe hc).2 _ hn)

end Trajectory.Plan
end Critical
