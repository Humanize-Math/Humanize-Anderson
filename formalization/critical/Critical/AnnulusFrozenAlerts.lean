import Critical.TransitCloudNear
import Critical.TransitLockedFlow
import Critical.AnnulusFrozenLoose

/-! Mixed-radius independence for the latest upper alarm and
the intersection of an arbitrary earlier list. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass Topology
local instance annulusFrozenAlertsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N L B c R γ H κ : ℝ} {q : Plan β}
  (m : Method q.setup) (i : Cutoff) (b : Mesh q.setup N (micro L B i))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) {G : KineticMatrix} (hG : matrixCube G (1/8))

def lockedAlerts (c R : ℝ) (x : ℕ → UnitTorus) (j : ℕ) :=
  m.major W φ i b B c (matrixKinetic G hG) (matrixHeat G hG) hn j
    (x j) (R*Real.sqrt (b.t (j+1)))

theorem locked_far (hl : 0 ≤ L) (hb : 0 < B) (hr : 0 < R) (x : ℕ → UnitTorus)
    {j : ℕ} (hj : j < b.k) {t : Finset ℕ} (ht : ∀ l ∈ t, l < j)
    (hf : ∀ l ∈ t, m.spreadAt φ L B R * Real.sqrt (b.t (j+1)) < dist (x j) (x l)) :
    IndepSet (m.lockedAlerts W φ i b hn hG c R x j)
      (Cloud.simultaneous (m.lockedAlerts W φ i b hn hG c R x) t) (supply P) := by
  let w := Real.sqrt (b.t (j+1))
  let D := 2*(R*w)
  let U := D+m.padding φ i b j
  let A (l : ℕ) := testing D (x l)
  let C (l : ℕ) := testing U (x l)
  have hc (l) : IsCompact (A l) := Metric.isClosed_closedBall.isCompact
  have hu (l) : ∀ z ∈ A l, Metric.closedBall z (m.padding φ i b j) ⊆ C l := by
    intro z hz y hy
    exact Metric.mem_closedBall.mpr ((dist_triangle y z (x l)).trans
      ((add_le_add (Metric.mem_closedBall.mp hy) (Metric.mem_closedBall.mp hz)).trans_eq
        (add_comm _ _)))
  refine m.localized_indep W φ i b hj (hc j)
    (isCompact_iUnion (fun l : t => hc l.val)) (hu j)
    (V := ⋃ l : t, C l.val) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hz
    exact (hu l.val z hl).trans (Set.subset_iUnion (fun i : t => C i.val) l)
  · refine Set.disjoint_left.mpr fun y hy hz => ?_
    obtain ⟨l,hl'⟩ := Set.mem_iUnion.mp hz
    have hh := hf _ l.property
    have hh' : dist (x j) (x l) ≤ U+U := (dist_triangle _ y _).trans
      (add_le_add ((dist_comm _ _).trans_le (Metric.mem_closedBall.mp hy))
        (Metric.mem_closedBall.mp hl'))
    have hp := m.separation_bound φ i b hl hb le_rfl _ hj
    unfold spreadAt at hh
    unfold U D w at hh'
    linarith only [hh,hh',hp,m.cellRadius_pos b zero_lt_one j]
  · have := Real.sqrt_pos.mpr (b.pos (j+1))
    exact m.localized_major W φ i b B c (matrixKinetic G hG) (matrixHeat G hG) hn
      le_rfl (by positivity) (Set.Subset.refl _)
  · refine m.localized_inter W φ i b fun l hl => ?_
    have hlj := (ht l hl).le
    have hpl := Real.sqrt_pos.mpr (b.pos (l+1))
    refine m.localized_major W φ i b B c (matrixKinetic G hG) (matrixHeat G hG) hn
      hlj (by positivity) ?_
    refine Set.Subset.trans (Metric.closedBall_subset_closedBall ?_)
      (Set.subset_iUnion (fun l : t => A l.val) ⟨l,hl⟩)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (b.increasing (Nat.succ_le_succ hlj) hj)) hr.le) (by norm_num)


theorem locked_near (hl : 0 ≤ L) (hb : 0 < B) (hr : 0 < R) (x : ℕ → UnitTorus)
    {j : ℕ} (hj : j < b.k) (p : Fin (b.tiles j).n)
    {k : ℕ} (hq : j < k) {ξ : ℝ}
    (hs : Cloud.LocalPrice W φ (Locked.physical W φ m L B N i c ξ hG hn b) k κ H)
    (hv : m.lockedAlerts W φ i b hn hG c R x j ⊆ ((Locked.physical W φ m L B N i c ξ hG hn b).site j p).relaxed)
    {t : Finset ℕ} (ht : t.Nonempty) (ht' : ∀ l ∈ t, l < j)
    (hf : ∀ l ∈ t, (2*R+m.spreadAt φ L B R + m.separation φ L B)*
      Real.sqrt (b.t (l+1)) ≤ κ*Real.sqrt (b.t (j+1)))
    (hg : Cloud.together x (fun l => m.spreadAt φ L B R * Real.sqrt (b.t (l+1))) t) :
    let E := m.lockedAlerts W φ i b hn hG c R x
    (supply P).real (E j ∩ Cloud.simultaneous E t) ≤
      Real.exp (-κ*i.length)*(supply P).real (Cloud.simultaneous E t) +
        Real.exp (-H*i.length) := by
  intro E
  obtain ⟨y,hy⟩ := hg
  let l := t.max' ht
  have hl' : l ∈ t := t.max'_mem ht
  have hlj := ht' l hl'
  let w := Real.sqrt (b.t (l+1))
  let D := m.spreadAt φ L B R
  let U := (2*R+D)*w
  have hw : 0 < w := Real.sqrt_pos.mpr (b.pos _)
  have hd : 0 < D := m.spreadAt_pos φ hr
  have hu : 0 < U := by unfold U; positivity
  have hp : U + m.padding φ i b l ≤ κ*Real.sqrt (b.t (j+1)) := by
    have he := m.separation_bound φ i b hl hb le_rfl _ (hlj.trans hj)
    have hsep := mul_pos (m.separation_pos φ L B) hw
    have he' := hf _ hl'
    unfold U D w
    unfold w at hsep
    linarith only [he,he',hsep,m.cellRadius_pos b zero_lt_one l]
  refine (measureReal_mono (Set.inter_subset_inter hv Set.Subset.rfl)).trans
    (hs j hq p l hlj y U hu hp _ ?_)
  refine m.localized_inter W φ i b fun k hk => ?_
  have hkl : k ≤ l := t.le_max' k hk
  have hpos := Real.sqrt_pos.mpr (b.pos (k+1))
  refine m.localized_major W φ i b B c _ _ _ hkl (mul_pos hr hpos) ?_
  intro z hz
  refine Metric.mem_closedBall.mpr ((dist_triangle z (x k) y).trans
    ((add_le_add (Metric.mem_closedBall.mp hz) (hy k hk)).trans ?_))
  change 2*(R*Real.sqrt (b.t (k+1))) + D*Real.sqrt (b.t (k+1)) ≤ U
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (b.increasing (Nat.succ_le_succ hkl)
    (hlj.trans hj))) (by positivity)

end Critical.Shield.Method
