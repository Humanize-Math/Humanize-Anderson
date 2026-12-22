import Critical.ContactTrial
import Critical.NodeCount

/-! The reference resolvent in each tile has exactly the law
of the replay before that layer plus its independent mask. -/
noncomputable section
namespace Critical.Shield.Method
open Seed Collar PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 380000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N n L B : ℝ} {q : Plan β}
  (m : Method q.setup) (r : Mesh q.setup N (micro L B i))
  (c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)
  {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)
  (T : UnitTorusOperator) (f : UnitTorusL2) {δ K : ℝ} (o : ActiveRadius δ N)

open Trajectory.FirstContact

theorem contact_cell (hT : HeatProfile T) (hg : 0 < coupling i.strength i.ε)
    (hj : j < r.k) (hn' : 1 ≤ n) (hN : 0 < N)
    (hc : 11*scoreCost f uniformCost q.δ n (coupling i.strength i.ε)*Node.overlap q.R N*
      (((coupling i.strength i.ε)^5)⁻¹)^2 ≤ K*N^K)
    (hcount : ((r.tiles j).n:ℝ) ≤ Real.exp (5*o.n))
    (ha : ∀ t, (supply P).real (m.active W φ i r B c d a hn j t) ≤ o.p)
    (ht : ∀ t, m.ContactSite W φ i r c hn j t hp T f o d a) :
    ∃ b : Cell (maskedScore (normalProduct (Seed.product P))
      (m.live W φ i r B c d a hn j) T (coupling i.strength i.ε) f)
        p₀ f (coupling i.strength i.ε) K δ N, b.P = T := by
  let l := m.staged i r B c d a hn j j
  let R (z : Cells.Mask (r.tiles j).n × Tape j) :=
    scalarInverse T (coupling i.strength i.ε) (l.sample z.1) z.2
  have hm := Node.overlap_pos q.spread hN
  let h := (r.tiles j).expanded (r.pos (j+1)) (r.unit (j+1) hj) (mul_pos q.spread hN)
  refine ⟨{
    a := o
    S := World j (r.tiles j).n
    T := Cells.Mask (r.tiles j).n × Tape j
    η := m.world W φ i r j n hp
    ξ := m.referenceWorld W φ i r j hp
    D := m.trigger i r B c d a hn j
    refresh := fun _ => baseline
    activation := m.trigger_measurable i r B c d a hn j
    measurable := fun _ => measurable_baseline
    law := fun _ => m.baseline_law W φ i r j n hp
    independent := fun t => m.trigger_independent W φ i r B c d a hn j t hp hn' hj
    probability := fun t => (m.trigger_probability W φ i r B c d a hn j t hp).trans_le (ha t)
    E := (r.tiles j).region (q.R*N)
    M := Node.overlap q.R (N)
    nonnegative := hm.le
    regions := h.measurable
    multiplicity := h.overlap
    P := T
    R := R
    U := scoreCost f uniformCost q.δ n (coupling i.strength i.ε)
    norm := hT.bound
    nonneg := score_nonneg (by unfold uniformCost; positivity) q.pos hg
    allowance := hc
    inverse := fun z => hT.bounded hg (l.sample z.1) z.2
    vector := ?_
    count := hcount
    single := ?_ },rfl⟩
  · let F (x : Cells.Mask (r.tiles j).n) (ω : Tape j) :=
      scalarInverse T (coupling i.strength i.ε) (l.sample x) ω (Cell.probe f)
    change Measurable (Function.uncurry F)
    have hf (x) : Measurable (F x) :=
      (hT.measurable hg (l.sample x)).apply_continuousLinearMap (Cell.probe f)
    intro s hs
    have he : Function.uncurry F ⁻¹' s =
        ⋃ x : Cells.Mask (r.tiles j).n, {x} ×ˢ (F x ⁻¹' s) := by
      ext z
      simp [Function.uncurry]
    rw [he]
    exact MeasurableSet.iUnion fun x => (measurableSet_singleton x).prod (hf x hs)
  · intro t
    have h' (z : World j (r.tiles j).n) :
        (m.trigger i r B c d a hn j t).indicator (fun _ => (1:ℝ)) z =
        (m.event i r B c d a hn j t).indicator (fun _ => (1:ℝ)) (z.2.2 t) := by
      by_cases hz : z ∈ m.trigger i r B c d a hn j t
      · rw [Set.indicator_of_mem hz,Set.indicator_of_mem (show z.2.2 t ∈ m.event i r B c d a hn j t from hz)]
      · rw [Set.indicator_of_not_mem hz,Set.indicator_of_not_mem (show z.2.2 t ∉ m.event i r B c d a hn j t from hz)]
    simp_rw [h']
    exact ht t

end Critical.Shield.Method
