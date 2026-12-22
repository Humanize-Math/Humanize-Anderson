import Critical.JointCluster

/-! Conversion from good events for two actual samples to the
probability estimate required by the mass variation argument. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 96000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N L B c v S a : ℝ} {s : Plan β}
  (m : Method s.setup) (i : Cutoff) (r : Mesh s.setup N (micro L B i))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) {G : KineticMatrix} (hG : matrixCube G (1/8))

def RegularRows (c v S a : ℝ) : Prop :=
  ∃ (K : ℕ) (D : ℝ), Ladder.price K ≤ a ∧
    (supply P).real {z | ¬ m.Cluster W φ i r (matrixKinetic G hG) (matrixHeat G hG)
      hn c v S D K z} ≤ Real.exp (-m.badRate*N)

theorem price_eventually : ∀ᶠ S : ℝ in atTop, ∀ {N τ : ℝ} (r : Mesh s.setup N τ),
    N ≤ 2*S → m.markCost switch_exists.choose*(1+r.k*s.M) ≤ S^2 := by
  have hu := m.cluster_score_cost switch_exists.choose_spec.1.le
  have hm : 0 ≤ s.M := s.setup.nonneg
  have hk := s.setup.loss.pos
  let C := m.markCost switch_exists.choose * (1+2*s.setup.loss.K*s.M)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop C] with S hs hC
  intro N τ r hN
  have hh : (r.k:ℝ) ≤ s.setup.loss.K*(2*S) :=
    r.count.trans (mul_le_mul_of_nonneg_left hN hk.le)
  refine le_trans (b := C*S) ?_ (by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hC (zero_le_one.trans hs))
  unfold C
  rw [mul_assoc (m.markCost _)]
  apply mul_le_mul_of_nonneg_left _ hu
  linarith only [hs,mul_le_mul_of_nonneg_right hh hm]

theorem rows_of_cluster (hl : 0 ≤ L) (hb : 0 < B)
    (fit : Fits s.setup N ⌊i.length⌋₊ m.width.B) (hp : Principal (matrixKinetic G hG))
    (good : s.setup.Good N ⌊i.length⌋₊) (norms : Collar.normalized m)
    (hc : |c-1| ≤ L/i.ε^2) (hv : |v-1| ≤ L/i.ε^2)
    (hs : 2 ≤ S) (hS : m.markCost switch_exists.choose*(1+r.k*s.M) ≤ S^2)
    (h : m.RegularRows W φ i r hn hG c v S a) : m.RowControl W φ i r hn hG c v S a := by
  obtain ⟨K,D,ha,hh⟩ := h
  intro k hk y
  refine (measureReal_mono ?_).trans hh
  intro z hz hgood
  have hz' : r.t (k+1)*S^a*|v-c| < |m.decisionAt W φ i r B (matrixKinetic G hG)
      (matrixHeat G hG) hn v k z y - m.decisionAt W φ i r B (matrixKinetic G hG)
      (matrixHeat G hG) hn c k z y| := hz
  apply not_le_of_gt hz'
  refine (m.cluster_bound W φ i r (matrixKinetic G hG) hn hG hl hb fit rfl hp good
    norms hc hv hs hS hgood k hk y).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hs]) ha)
    (r.pos _).le) (abs_nonneg _)

end Critical.Shield.Method

