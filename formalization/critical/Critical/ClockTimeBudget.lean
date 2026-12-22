import Critical.ClockTrimBudget

/-! Numerical margins used to place the two measurement endpoints.
The left boundary layer is inside the logarithmic initial window,
and the right boundary is before the actual retained cutoff. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}



variable {n : ℕ} {index : ℕ → ℕ} {time : ℕ → ℝ}



variable {L M : ℝ}

def leftTime (N L : ℝ) := -L + Real.log N/64

def firstTime (N L : ℝ) := -L + Real.log N/40

theorem TrimBudget.timed (h : TrimBudget i C D N K δ)
    (hj : 0 < Real.sqrt G.det) (hG : matrixCube G (1/8))
    (hω : 0 < ω) (hd : δ ≤ ω/512)
    (hl : N ≤ L) (hu : L ≤ 2*N) (hm : M ≤ N) (hm' : N ≤ 2*M)
    (h₀ : r.logRadius 0 ≤ -L) (hy : -M/200 ≤ r.logRadius (r.k+1))
    (hn : (r.k:ℝ)+1 ≤ D*N) :
    ∃ p : Trim r G i C D N K δ, p.l = leftTime N L ∧ p.u = -M/200 ∧ p.ω = ω ∧
      Real.log N/200 ≤ p.time 0 + L ∧ p.time 0 + L ≤ Real.log N/32 ∧
      2*δ*Real.log N ≤ p.ω*(p.l-r.logRadius 0) ∧ p.time p.n = -M/100 := by
  have hN := h.unit.trans h.large
  have hl₀ := Real.log_nonneg hN
  have hlog := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hN)
  have he := mul_le_mul_of_nonneg_right hd hl₀
  have ha : r.logRadius 0 ≤ firstTime N L := by
    unfold firstTime
    linarith only [h₀,hl₀]
  have hb : δ*Real.log N ≤ ω*(firstTime N L-leftTime N L) := by
    unfold firstTime leftTime
    linarith only [he,mul_nonneg hω.le hl₀]
  have hf : δ*Real.log N ≤ ω*(-M/200- -M/100) := by
    linarith only [he,mul_le_mul_of_nonneg_left
      (by linarith only [hN,hlog,hm'] : Real.log N/512 ≤ -M/200- -M/100) hω.le]
  have hl' : firstTime N L ≤ -M/100 := by
    unfold firstTime
    linarith only [hlog,hl,hN,hm]
  have ht : -M/100 - firstTime N L ≤ 4*N := by
    unfold firstTime
    linarith only [hu,hN,hm',hl₀]
  obtain ⟨p,h₁,h₂,h₃,h₄,h₅⟩ := h.cut hj hG hω hb hf ha hl'
    (by linarith only [hy,hN,hm']) ht hn
  refine ⟨p,h₁,h₂,h₃,?_,?_,?_,h₅⟩
  · rw [h₄,firstTime]
    linarith only [hl₀]
  · rw [h₄,firstTime]
    linarith only [hl₀]
  rw [h₁,h₃,leftTime]
  linarith only [he,mul_le_mul_of_nonneg_left h₀ hω.le,mul_nonneg hω.le hl₀]

end Critical.TwoLoop.Physical
