import Critical.ClockRates
import Critical.ClockCubic
import Critical.ClockDet
import Critical.ClockPhysical

/-!
§9. Run a measured flow from the microscopic end of the actual
record to the common observation radius. The terminal partial step
uses the physical cutoff in both the time and the variance.
-/
noncomputable section
namespace Critical.Trajectory.Chart
open TwoLoop Set
set_option maxHeartbeats 480000

structure Measured (p : Endpoint) (K N δ : ℝ) : Prop where
  start : p.run.time 0 + p.L ≤ K*Real.log N
  constant : |p.A| ≤ K
  cubic : p.CubicTest K (N^(-δ))
  trace : p.TraceTest K (N^(-δ))
  flow : Nonempty (p.run.Observations K N δ)

variable {q : Chart} {i : Cutoff} {x K D δ : ℝ} {j l : ℕ}

def PhysicalBounds (q : Chart) (i : Cutoff) (x : ℝ) (j : ℕ) (D : ℝ) :=
  ∀ l ∈ Icc j (j+1), ∀ p : Endpoint, q.Anchored i x l p →
    p.q ≤ D / scale j ∧ p.D ≤ D ∧ 1/p.D ≤ D

theorem PhysicalBounds.mono (h : q.PhysicalBounds i x j K) (hD : K ≤ D) :
    q.PhysicalBounds i x j D := by
  intro l hl p hp
  obtain ⟨h₁,h₂,h₃⟩ := h l hl p hp
  exact ⟨h₁.trans (div_le_div_of_nonneg_right hD (scale_pos j).le),h₂.trans hD,h₃.trans hD⟩

theorem Measured.price {p : Endpoint} (h : Measured p K (scale j) δ)
    (hp : q.Anchored i x l p) (hj : j < i.last) (hl : l ∈ Icc j (j+1))
    (hK : 1 ≤ K) (hD : K ≤ D)
    (hb : q.PhysicalBounds i x j D) (hs : RangeOK K D (scale j) δ) :
    ∃ z : Endpoint, q.Anchored i x l z ∧ z.run = p.run ∧ z.D = p.D ∧ z.A = p.A ∧
      z.penalty ≤ Endpoint.charge D * scale j ^ (-δ) := by
  have ht : p.L ≤ 4*scale j := by
    rw [hp.length,lengthAt_eq]
    rcases (show l = j ∨ l = j+1 by obtain ⟨_,_⟩ := hl; omega) with hl' | hl' <;> rw [hl']
    · rw [lengthAt,if_pos hj]
      linarith only [scale_pos j]
    · exact (lengthAt_succ hj).2.le
  obtain ⟨hq,hd,hi⟩ := hb l hl p hp
  obtain ⟨ho⟩ := h.flow
  obtain ⟨z,hr,hD',ha,hL,hq',he⟩ :=
    hs.replace hK hD ht hq hd hi h.start h.constant h.cubic.bound h.trace.bound ho
  exact ⟨z,⟨hL.trans hp.length,hD'.trans hp.coefficient,hq'.trans hp.variance⟩,hr,hD',ha,he⟩

end Critical.Trajectory.Chart
