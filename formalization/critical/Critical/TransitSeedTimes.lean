import Critical.TransitSeedCharge
import Critical.RollingFirst

noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Modes Readout Filter Set
open scoped FixedMass
local instance transitSeedTimesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

open Critical.Budget
namespace View
variable {β N Z : ℝ} (q : Plan β)


variable {q} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {i : Cutoff} {L B τ : ℝ} {n : ℕ} (r : Mesh q.setup N τ)

def cut := r.firstFace (-(2*β)*N)
def index (Z : ℝ) := r.firstFace (-a*Z)

variable (h : Charges q N Z) (hs : Opening φ W q L B N i n τ)

private theorem micro_low (hs : Opening φ W q L B N i n τ) :
    r.logPoint 0 ≤ -N := by
  rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]
  have he : r.t 0 ≤ Real.exp (-N)^2 := by
    exact r.start.trans_le hs.top
  have ht := Real.log_le_log (Real.sqrt_pos.mpr (r.pos 0)) (Real.sqrt_le_sqrt he)
  rwa [Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp] at ht

include h in
theorem interval : -N ≤ -a*Z ∧ -a*Z ≤ -(2*β)*N ∧ -(2*β)*N ≤ -β*N := by
  have hn := h.positive
  have hb := mul_le_mul_of_nonneg_right h.tiny hn.le
  have hp := mul_pos q.beta hn
  unfold a
  constructor
  · linarith only [h.pos,h.low]
  constructor
  · linarith only [hb,h.upper,h.pos]
  · linarith only [hp]

include hs in
theorem cutoff (ht : β ≤ 1/100000000) :
    cut r ≤ r.k ∧ r.t (cut r) ≤ Real.exp (-(2*β)*N)^2 ∧
      Real.exp (-(2*β)*N)^2 ≤ (1+10*q.δ/2)*r.t (cut r) := by
  have hn : 0 < N := by linarith only [hs.good.1.2.1]
  have hu : r.logPoint r.k = -β*N := by
    rw [Mesh.logPoint,min_self,r.stop,show -2*β*N = -β*N + -β*N by ring,
      Real.exp_add,← sq,Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp]
  obtain ⟨hl,ha⟩ := r.first_spec ((micro_low r hs).trans (show -N ≤ -(2*β)*N by
    nlinarith only [hn,ht])) (by rw [hu]; nlinarith only [hn,q.beta])
  let hw := r.onArc hl ha
  have h₀ := hw.before
  have h₁ := hw.after
  have he : hw.s = -(-(2*β)*N) := rfl
  rw [he,RealAxis.HeatSymbol.time,neg_neg] at h₀ h₁
  exact ⟨hl,h₀,h₁⟩

include h hs in
theorem radius :
    index r Z ≤ cut r ∧ r.t (index r Z) ≤ RealAxis.HeatSymbol.time (a*Z) ∧
      RealAxis.HeatSymbol.time (a*Z) ≤ (1+10*q.δ/2)*r.t (index r Z) ∧
      r.t (index r Z) ≤ Real.exp (-(a/4)*N)^2 := by
  have hu : r.logPoint r.k = -β*N := by
    rw [Mesh.logPoint,min_self,r.stop,show -2*β*N = -β*N + -β*N by ring,
      Real.exp_add,← sq,Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp]
  obtain ⟨h₀,h₁,h₂⟩ := interval h
  obtain ⟨hl,ha⟩ := r.first_spec ((micro_low r hs).trans h₀)
    (by rw [hu]; exact h₁.trans h₂)
  obtain ⟨_,hb⟩ := r.first_spec ((micro_low r hs).trans (h₀.trans h₁)) (by rwa [hu])
  let hw := r.onArc hl ha
  have he : hw.s = a*Z := by change -(-a*Z) = _; ring
  have hx := hw.before
  have hy := hw.after
  rw [he] at hx hy
  refine ⟨r.first_le (h₁.trans hb.2),hx,hy,hx.trans ?_⟩
  apply pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr _)
  unfold a; linarith only [h.upper]

end View
end Critical.Seed
