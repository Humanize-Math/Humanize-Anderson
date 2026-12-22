import Critical.TransitMidLength

noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Modes Readout Filter Set
open scoped FixedMass
local instance transitMidRangeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

open Critical.Budget
namespace View
variable {β N Z : ℝ} (q : Plan β)


variable {q} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {i : Cutoff} {L B τ : ℝ} {n : ℕ} (r : Mesh q.setup N τ)

variable (h : Middle q N Z) (hs : Opening φ W q L B N i n τ)

private theorem mid_low (hs : Opening φ W q L B N i n τ) :
    r.logPoint 0 ≤ -N := by
  rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]
  have he : r.t 0 ≤ Real.exp (-N)^2 := by
    exact r.start.trans_le hs.top
  have ht := Real.log_le_log (Real.sqrt_pos.mpr (r.pos 0)) (Real.sqrt_le_sqrt he)
  rwa [Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp] at ht

include h hs in
theorem middle_radius :
    index r Z ≤ cut r ∧ r.t (index r Z) ≤ RealAxis.HeatSymbol.time (a*Z) ∧
      RealAxis.HeatSymbol.time (a*Z) ≤ (1+10*q.δ/2)*r.t (index r Z) ∧
      r.t (index r Z) ≤ Real.exp (-(250000*β)*N)^2 := by
  have hu : r.logPoint r.k = -β*N := by
    rw [Mesh.logPoint,min_self,r.stop,show -2*β*N = -β*N + -β*N by ring,
      Real.exp_add,← sq,Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp]
  obtain ⟨h₀,h₁,h₂⟩ := h.interval
  obtain ⟨hl,ha⟩ := r.first_spec ((mid_low r hs).trans h₀)
    (by rw [hu]; exact h₁.trans h₂)
  obtain ⟨_,hb⟩ := r.first_spec ((mid_low r hs).trans (h₀.trans h₁)) (by rwa [hu])
  let hw := r.onArc hl ha
  have he : hw.s = a*Z := by change -(-a*Z) = _; ring
  have hx := hw.before
  have hy := hw.after
  rw [he] at hx hy
  refine ⟨r.first_le (h₁.trans hb.2),hx,hy,hx.trans ?_⟩
  apply pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr _)
  linarith only [h.scale]

end View
end Critical.Seed
