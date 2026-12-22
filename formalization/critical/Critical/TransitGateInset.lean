import Critical.TransitInset

/-! Any shot with a successor strictly inside its clipping box is in
the middle third at the start.  Keep the two measurement errors in
their original variance units until the final division. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Set Shooting
open scoped FixedMass
local instance transitGateInsetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

namespace Cap
variable {B u q a v R : ℝ}

theorem Radial.spare (r : Radial B q a v R) : r.A/2 + r.J ≤ B/100 := by
  unfold J
  linarith only [r.nonneg,r.large,r.small]

theorem Radial.pull (r : Radial B q a v R) (hb : 0 < B) (hv : |v/q| ≤ B)
    (hr : 500 ≤ R) : |a| ≤ B/80*q := by
  rw [← div_le_iff₀ r.qpos,← abs_of_pos r.qpos,← abs_div]
  by_contra! h
  have hp : 0 ≤ |a/q|-r.A/2-r.J := by linarith only [h,hb,r.spare]
  linarith only [mul_le_mul_of_nonneg_right hr hp,r.run.growth,h,hv,hb,r.spare]

theorem Hold.pull (p : Hold B u a q) (hb : 0 < B) (ha : |a| ≤ B/80*q) :
    |u| ≤ B/3 := by
  obtain ⟨h₀,h₁,hl,_⟩ := p.ratio
  have hq : q ≤ 3*p.q₀ := by linarith only [(le_div_iff₀ h₁).mp hl]
  have hd : p.d^2 ≤ 1 := by simpa using pow_le_pow_left₀ p.radius.1.le p.radius.2 2
  have he : |p.d^2*p.μ₁-p.d^2*p.μ₀| ≤ B/60*q := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hd).trans (p.path.movement.trans p.motion)
  have hh : |p.a₀-a| ≤ B/60*p.q₀+B/60*q+B/60*q+B/20*q := by
    have hs := p.scheme
    have hn := p.newScale
    rw [abs_sub_comm] at he hs hn
    exact (abs_sub_le _ p.a₁ _).trans (add_le_add
      ((abs_sub_le _ (p.d^2*p.μ₁) _).trans (add_le_add
        ((abs_sub_le _ (p.d^2*p.μ₀) _).trans (add_le_add p.oldScale he)) hn)) hs)
  rw [p.prior,abs_div,abs_of_pos h₀,div_le_iff₀ h₀]
  linarith only [abs_sub_abs_le_abs_sub p.a₀ a,hh,ha,
    mul_le_mul_of_nonneg_left hq hb.le,mul_pos hb h₀]

theorem Sweep.deep {D : Set ℝ} {F : ℝ → ℝ} (p : Sweep B F D) {x : ℝ}
    (hb : 0 < B) (hx : x ∈ D) (hlen : 10 ≤ p.time p.last - p.time p.first)
    (hh : Hold B u (p.a (x,p.first)) (p.q x)) (hv : |F x| ≤ B) :
    |u| ≤ B/3 := by
  rw [p.output x hx] at hv
  rw [Shield.Method.MeanPath.clip_small hb hv] at hv
  let r := (p.radial x hx p.first p.start.1 (p.start.2 (p.stops x hx))).some
  apply hh.pull hb
  apply r.pull hb hv
  have he : p.stop x = p.last :=
    (p.finish.2 (p.stops x hx)).eq_or_lt.resolve_right fun h => by
      exact (not_lt.mpr ((p.exit_value hx h).trans hv)) (by linarith only [hb])
  rw [he]
  have hge : 6 ≤ Real.exp 5 := by linarith only [Real.add_one_le_exp 5]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6) hge 4
  rw [← Real.exp_nat_mul] at hp
  exact (le_trans (by norm_num : (500:ℝ) ≤ 6^4) hp).trans
    (Real.exp_le_exp.mpr (by norm_num; linarith only [hlen]))

end Cap

namespace Trajectory.Plan
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier} {p : Plan} {b : MassBox φ}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)} {i : Cutoff}

theorem History.deep (h : p.History b W i)
    (hs : 100*b.B ≤ b.value W i (b.ends i).1 ∧ 100*b.B ≤ -b.value W i (b.ends i).2)
    {n : ℕ} (hn : n < p.k) : |p.F n p.base| ≤ p.B/3 := by
  have hc := p.conditions b W i h.motion hs
  obtain ⟨r,hl,hr⟩ := h.step n hn _ (hc.strips.admissible n hn.le)
  have he := hc.inside n hn.le
  exact r.deep hc.pos he hl (hr _ he).some ((p.safe hc).2 _ hn)

end Trajectory.Plan
end Critical

