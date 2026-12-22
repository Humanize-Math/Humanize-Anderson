import Critical.NodeTrial
import Critical.NodeCount

/-! All requirements of the masked interpolation are met on a
single common law for all cells of a layer. -/
noncomputable section
namespace Critical.Shield.Method
open Seed Collar PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 270000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β n L B : ℝ} {q : Plan β}
  (m : Method q.setup) {m₀ : ℕ} (r : Mesh q.setup (scale m₀) (micro L B i))
  (c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)
  {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)
  {c₀ : ℝ} (e : Schedule c₀) (u v : ℕ) {rr : Rates e.budget} (p : Activation rr)
  (o : ActiveRadius e.β (scale m₀))

theorem node_cell (hs : Node.Small e m₀) (hu : u ∈ Finset.range e.n)
    (hj : j < r.k) (hn' : 1 ≤ n) (hc : 704 ≤ p.C)
    (hcount : ((r.tiles j).n:ℝ) ≤ Real.exp (5*o.n))
    (ha : ∀ t, (supply P).real (m.active W φ i r B c d a hn j t) ≤ o.p)
    (ht : ∀ t, m.NodeSite W φ i r c hn j t hp e m₀ u v o d a p) :
    Nonempty (MaskedCell p m₀ o (m.actualMean W φ i r B c d a hn j e m₀ u v) p₀) := by
  let l := m.staged i r B c d a hn j j
  let R (z : Cells.Mask (r.tiles j).n × Tape j) := Node.resolvent e m₀ u v (l.sample z.1) z.2
  have hm := Node.overlap_pos q.spread (scale_pos m₀)
  let h := (r.tiles j).expanded (r.pos (j+1)) (r.unit (j+1) hj) (mul_pos q.spread (scale_pos m₀))
  refine ⟨{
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
    E := (r.tiles j).region (q.R*scale m₀)
    M := Node.overlap q.R (scale m₀)
    nonnegative := hm.le
    regions := h.measurable
    multiplicity := h.overlap
    W := Node.field e m₀ u
    R := R
    U := (Node.overlap q.R (scale m₀))⁻¹
    norm := Node.bounded_addend e m₀ u hs hu
    nonneg := inv_nonneg.mpr hm.le
    allowance := Node.pay_overlap q.spread (scale_pos m₀) hc
    inverse := fun z => Node.norm_res z.2 e m₀ u v (l.sample z.1)
    weight_measurable := ?_
    count := hcount
    single := ?_ }⟩
  · intro t
    let F (x : Cells.Mask (r.tiles j).n) (ω : Tape j) :=
      ExtraLift.localSq (h.E t) (e.data m₀).e (Node.field e m₀ u)
        (Node.resolvent e m₀ u v (l.sample x) ω) (o.w/e.d m₀)
    change Measurable (Function.uncurry F)
    apply Seed.joint
    exact fun x => Node.measured_mass e m₀ u v (l.sample x) _ _ _ (h.measurable t)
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
