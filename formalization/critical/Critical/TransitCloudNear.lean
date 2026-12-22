import Critical.TransitCloudKernel

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Alarm
open scoped FixedMass Topology
local instance transitCloudNearInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 840000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N L B c R γ H κ : ℝ} {q : Plan β}
  (m : Method q.setup) (i : Cutoff) (b : Mesh q.setup N (micro L B i))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) {G : KineticMatrix} (hG : matrixCube G (1/8))

theorem near_stopped (hl : 0 ≤ L) (hb : 0 < B) (hr : 0 < R) (x : ℕ → UnitTorus)
    {j : ℕ} (hj : j < b.k) (p : Fin (b.tiles j).n)
    {k : ℕ} (hq : j < k) {ξ : ℝ}
    (hs : Cloud.LocalPrice W φ (physical W φ m L B N i c ξ hG hn b) k κ H)
    (hv : m.alerts W φ i b hn hG c R x j ⊆ ((physical W φ m L B N i c ξ hG hn b).site j p).relaxed)
    {t : Finset ℕ} (ht : t.Nonempty) (ht' : ∀ l ∈ t, l < j)
    (hf : ∀ l ∈ t, (2*R+m.spreadAt φ L B R + m.separation φ L B)*
      Real.sqrt (b.t (l+1)) ≤ κ*Real.sqrt (b.t (j+1)))
    (hg : Cloud.together x (fun l => m.spreadAt φ L B R * Real.sqrt (b.t (l+1))) t) :
    let E := m.alerts W φ i b hn hG c R x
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
