import Critical.MaskPaintMoment
import Critical.MaskBoxes

/-! A uniform moment bound and a uniform IMS width for every active
layer. At most a linear number of heat truncations contribute, so their
entire second moment is bounded by one on the tail of the sequence. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

variable {β N τ n D : ℝ} {s : Setup β}

structure Fits (s : Setup β) (N n B : ℝ) : Prop where
  room : B ≤ Real.exp (β*N)
  loss : s.loss.K*N*(64*s.M/n^2) ≤ 1

theorem fits (s : Setup β) (B : ℝ) : ∀ᶠ N in atTop, ∀ i : Cutoff, N ≤ i.length →
    Fits s N ⌊i.length⌋₊ B := by
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (B/β),
    eventually_ge_atTop (256*s.loss.K*s.M)] with N h₁ h₂ h₃
  intro i hi
  constructor
  · have hh := (div_le_iff₀ s.beta).mp h₂
    linarith only [hh,Real.add_one_le_exp (β*N)]
  · have hn : N/2 ≤ (⌊i.length⌋₊:ℝ) := by
      linarith only [hi,h₁,Nat.lt_floor_add_one i.length]
    have hh : 0 < N/2 := by linarith only [h₁]
    rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos (hh.trans_le hn)),one_mul]
    refine le_trans ?_ (pow_le_pow_left₀ hh.le hn 2)
    linarith only [mul_le_mul_of_nonneg_right h₃ (by linarith only [h₁] : 0 ≤ N)]

namespace Fits
variable {B : ℝ} (h : Fits s N n B) (r : Mesh s N τ)
include h

theorem patch (j : ℕ) (hj : j ≤ r.k) :
    B * Real.sqrt (r.t j) ≤ 1 := by
  have hw : Real.sqrt (r.t j) ≤ Real.exp (-β*N) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,?_⟩
    rw [sq,← Real.exp_add,show -β*N + -β*N = -2*β*N by ring]
    exact r.last j hj
  refine (mul_le_mul h.room hw (Real.sqrt_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,show β*N + -β*N = 0 by ring,Real.exp_zero]

theorem moment {Z : Type} [MeasurableSpace Z] (hn : 0 < n) (p : Paint Z)
    (d : Sample Z) (j : ℕ) (hj : j < r.k) (ω : Z)
    (a : RealAxis.HeatSymbol) (hc : HasMoment (Screen.corr a (r.t (j+1))) D) :
    let l := (p.flow r hn).layer d j
    HasMoment ((l.start.V ω + (l.full ω).U - d.V ω) + Screen.corr a (r.t (j+1))) (1+D) := by
  have hv := p.accumulated r hn d (j+1) ω
  have hM := s.nonneg
  have hcost : ((j+1:ℕ):ℝ)*(64*s.M/n^2) ≤ 1 :=
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hj).trans r.count) (by positivity)).trans h.loss
  let l := (p.flow r hn).layer d j
  change HasMoment ((l.start.V ω + (l.full ω).U - d.V ω) + _) _
  rw [l.full_U ω s.amp]
  exact (hv.mono hcost).add hc

end Fits
end Critical.Shield
