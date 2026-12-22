import Critical.AlarmGroups
import Critical.LocalUpperRange

/-! Independence of any family of separated cells on the common tape.
The actual event has the full dependence radius, while the intermediate
trigger uses only the chosen completion radius. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Method Filter
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

theorem separated_events (hj : j < r.k) {I : Type} (x : I → UnitTorus) {R : ℝ}
    (hd : Pairwise fun p q => 2*(R + m.padding φ i r j) < dist (x p) (x q))
    (S : I → Set (Tape j)) (hs : ∀ p, MeasurableSet (S p))
    (hS : ∀ p, ∀ u v : Tape j, parts (testing R (x p)) u = parts (testing R (x p)) v →
      (u ∈ S p ↔ v ∈ S p)) :
    iIndepSet (fun p => m.data W φ i r j ⁻¹' S p) (supply P) := by
  let X (p : I) := (S p).indicator (fun _ => (1:ℝ))
  have hm (p : I) : Measurable (X p) := measurable_const.indicator (hs _)
  have he (p : I) : (fun z => X p (m.data W φ i r j z)) ⁻¹' ({1} : Set ℝ) =
      m.data W φ i r j ⁻¹' S p := by
    ext z
    by_cases h : m.data W φ i r j z ∈ S p <;> simp [X,h]
  have hi : iIndepFun (fun p z => X p (m.data W φ i r j z)) (supply P) := by
    refine separated_groups W φ i m r j hj (fun p => testing R (x p))
      (fun p => Metric.closedBall (x p) (R+m.padding φ i r j))
      (fun _ => Metric.isClosed_closedBall.isCompact) ?_ ?_ X hm ?_
    · intro p y hy z hz
      exact Metric.mem_closedBall.mpr ((dist_triangle z y (x p)).trans
        ((add_le_add (Metric.mem_closedBall.mp hz) (Metric.mem_closedBall.mp hy)).trans_eq
          (add_comm _ _)))
    · intro p q hpq
      refine Set.disjoint_left.mpr fun y hy hz => ?_
      apply not_le_of_gt (hd hpq)
      rw [two_mul]
      exact (dist_triangle (x p) y (x q)).trans
        (add_le_add ((dist_comm _ _).trans_le (Metric.mem_closedBall.mp hy))
          (Metric.mem_closedBall.mp hz))
    · intro p u v huv
      have hh : parts (testing R (x p)) u = parts (testing R (x p)) v := by
        funext b
        exact ContinuousMap.ext fun y => huv b y y.property
      by_cases h : u ∈ S p
      · simp only [X,Set.indicator_of_mem h,Set.indicator_of_mem ((hS p u v hh).mp h)]
      · simp only [X,Set.indicator_of_not_mem h,Set.indicator_of_not_mem
          (mt (hS p u v hh).mpr h)]
  apply (iIndepSet_iff_meas_biInter
    (fun p => (hs p).preimage (m.data_measurable W φ i r j))).mpr
  intro t
  simpa only [he] using hi.measure_inter_preimage_eq_mul t
    (sets := fun _ => ({1} : Set ℝ)) (fun _ _ => measurableSet_singleton _)

theorem major_family (hj : j < r.k) {I : Type} (x : I → UnitTorus) {R : ℝ} (hR : 0 < R)
    (hd : Pairwise fun p q => 2*(2*R + m.padding φ i r j) < dist (x p) (x q)) :
    iIndepSet (fun p => m.major W φ i r B c d a hn j (x p) R) (supply P) := by
  refine separated_events W φ i m r j hj x hd
    (fun p => m.upper i r B c d a hn j (x p) R)
    (fun p => m.upper_measurable i r B c d a hn j (x p) R) ?_
  intro p u v huv
  simp only [upper,Set.mem_setOf_eq,completeAt_local j (x p) hR u v huv]

theorem active_family (hj : j < r.k) (hn' : 1 ≤ n) {I : Type}
    (t : I → Fin (r.tiles j).n)
    (hd : Pairwise fun p q => 2*(m.cellRadius r n j + m.padding φ i r j) <
      dist ((r.tiles j).center (t p)) ((r.tiles j).center (t q))) :
    iIndepSet (fun p => m.active W φ i r B c d a hn j (t p)) (supply P) := by
  simp_rw [active_eq]
  refine separated_events W φ i m r j hj (fun p => (r.tiles j).center (t p)) hd
    (fun p => m.event i r B c d a hn j (t p))
    (fun p => m.event_measurable i r B c d a hn j (t p)) ?_
  intro p u v huv
  exact ⟨m.event_local i r B c d a hn j hn' hj (t p) huv,
    m.event_local i r B c d a hn j hn' hj (t p) huv.symm⟩

end Critical.Shield.Alarm

