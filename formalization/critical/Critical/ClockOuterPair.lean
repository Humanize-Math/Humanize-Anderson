import Critical.ClockReadingChord
import Critical.ClockObservedAt
import Critical.ClockAdjacentIncrease
import Critical.LoopPair
import Critical.TransitAnchorRead

/-! The constant for comparing the two outer endpoints also
covers the motion on each complete dyadic strip. -/
noncomputable section
namespace Critical.Trajectory
open Chart Filter Set FixedMass TwoLoop Body Modes
open scoped FixedMass Topology
set_option maxHeartbeats 320000

namespace Rules
variable (r : Rules)

def outerCost :=
  max r.K (max (4*r.accumulated)
    (3*(2*Endpoint.charge r.allowance + clockCost r.accumulated r.δ)))

theorem outer_ge : r.K ≤ r.outerCost := le_max_left _ _

theorem outer_one : 1 ≤ r.outerCost := r.basic.1.trans r.outer_ge

theorem measurements (hδ : r.δ < 1/4) :
    ∀ᶠ j in atTop, RangeOK r.K r.allowance (scale j) r.δ :=
  scale_tendsto.eventually (RangeOK.eventually r.basic.1 r.basic.2.1 r.power hδ)

end Rules
namespace Chart
variable {q : Chart} {i : Cutoff} {j : ℕ} {x : ℝ} {e : Endpoint}

theorem anchor_entry (q : Chart) (h : AtPoint e i.length (entry i x)) :
    q.Anchored i x i.last e := by
  have hv : q.varianceAt i x i.last = e.q := by
    rw [varianceAt,cutoffAt,if_neg (lt_irrefl _),h.variance]
    rfl
  have h₀ : q.clockAt i x i.last = clock (entry i x) := by
    rw [clockAt,if_neg (lt_irrefl _),entry_clock]
  have hy := h.clock.trans (h₀.symm.trans (q.clockAt_eq i x i.last).symm)
  rw [hv,one_div,one_div,inv_inj] at hy
  exact ⟨by rw [cutoffAt,if_neg (lt_irrefl _),h.length],mul_right_cancel₀ e.hq.ne' hy,hv.symm⟩

theorem outer_adjacent (r : Rules) {β J C t : ℝ} {y : Body}
    (hj : j+1 = i.last) (hb : β ≤ 1) (hi : 1 ≤ i.length)
    (hw : RangeOK r.K r.allowance (scale j) r.δ)
    (hg : q.matrixAt i x j = G y)
    (ha : ∀ e : Endpoint, AtPoint e (scale j) y → q.Anchored i x j e)
    (hx : Safe β J i.length (entry i x)) (hy : Safe β J (scale j) y)
    (h : Balanced (couplingClock i.y-i.length) r.accumulated r.δ (scale j) (scale j) y)
    (h₁ : ObservedAt (entry i x) i.length (scale j) r.K r.δ C t)
    (h₂ : ObservedAt y (scale j) (scale j) r.K r.δ C t) :
    q.Adjacent i x j r.outerCost r.δ r.c := by
  obtain ⟨hl,hu⟩ := i.dyadic hi
  rw [← hj,scale_succ] at hl hu
  have hn := scale_pos j
  have hgap := h.tuned
  rw [← entry_clock (c:=x) i] at hgap
  obtain ⟨p,g,hp,hg',mp,mg,ap,ag,ht,hr⟩ := h₁.pair h₂ hx hy hb
    (by linarith only [hn,hl]) (by linarith only [hu]) r.basic.1 r.basic.2.1 r.basic.2.2 hw hgap
  have hc : 0 ≤ r.K := zero_le_one.trans r.basic.1
  have hm : matrixCube (q.matrixAt i x j) (r.outerCost/scale j) := by
    rw [hg]
    exact cube y (h.matrix.trans (div_le_div_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) hn.le))
  have hm' : matrixCube (q.matrixAt i x (j+1)) (r.outerCost/scale j) := by
    rw [hj,matrixAt,if_neg (lt_irrefl _)]
    intro l k
    rw [sub_self,abs_zero]
    exact div_nonneg (hc.trans r.outer_ge) hn.le
  refine ⟨p,g,Partition.comparison r.outer_one hw.large r.rate r.δ,ha _ hp,
    by rw [hj]; exact q.anchor_entry hg',mp.increase hc r.outer_ge hw.large r.power,
    mg.increase hc r.outer_ge hw.large r.power,ht,
    FiniteTest.common (B:=C) (hc.trans r.outer_ge) ap ag,?_⟩
  apply Partition.comparison_readings r.outer_one hw.large r.rate hm hm'
  exact hr.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
    (Real.rpow_nonneg hn.le _))

end Chart
end Critical.Trajectory
