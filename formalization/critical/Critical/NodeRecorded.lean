import Critical.NodeLayer
import Critical.NodeThreshold
import Critical.SamplingRecord

/-! Identification of the masked cells with the actual physical means
of the very same insertions as the prefix estimates. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 180000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {c B L : ℝ} (d : LocalPlan c) (q : Plan d.s.β) (m : Method q.setup)
  {j : ℕ} (p : Record.Point (scale j) L)


variable (h : Seed.Ready φ (Seed.copy W 0) q L B (scale j) p.i)
  (hv : RecordValid d q p) (ha : RecordBound W φ d q m p B) (hf : RecordAux W φ d q m p B)
  (hs : Fits q.setup (scale j) ⌊p.i.length⌋₊ m.width.B)
  (r : Mesh q.setup (scale j) (micro (L+1) B p.i))


include h hv ha hf hs in
theorem masked_record (basis : m.ReadyBasis φ (L+1) B)
    (x : m.NodeRange W φ d q (L+1) B j p.i)
    (u : ℕ) (hu : u ∈ Finset.range d.s.n) (v : ℕ) (hv' : v ∈ Finset.range d.s.n)
    (k : ℕ) (hk : k < r.k) :
    let a := recordedLayers W φ d q m p h hv ha hf hs r
    ∃ o : ActiveRadius d.s.β (scale j), ∀ p₀ ∈ Set.Icc (0:ℝ) 1,
      Nonempty (MaskedCell (d.linked q).activity j o
        (maskedMean d.s j (normalProduct (Seed.product P)) a k (u+1) (v+1)) p₀) := by
  intro a
  let hn := h.1.good.2.1.1
  have pos : 0 ≤ deviation p.i (recordDefect p) (micro (L+1) B p.i) (r.t (k+1)) :=
    (Real.exp_pos _).le
  obtain ⟨o,ho,hprob,hsize⟩ := active_length r k hk h.1.hl h.1.hb h.1.low h.1.high h.1.offset hv.2
    ⟨le_min zero_le_one pos,min_le_left _ _⟩ (min_le_right _ _)
  have hc : ((r.tiles k).n:ℝ) ≤ Real.exp (5*o.n) := by
    rw [hsize]
    exact cell_count r k hk h.1.hl h.1.hb h.1.low (scale_pos j).le h.1.offset
      (d.s.intermediate.le.trans d.upper)
  obtain ⟨C,hC⟩ := x.constant
  have ht : r.t (k+1) ≤ (d.s.d j)^2 := by rw [d.s.cap_eq]; exact r.last _ hk
  let G := matrixCube_of_upper p.symm p.cube
  have hmass := point_mass p.size.length p.mass
  have hq := principal_of_valid d q p hv
  refine ⟨o,?_⟩
  refine m.node_layer W φ p.i r p.c hn k d.s u v (d.linked q).activity o G
    h.1.hl h.1.hb x.grid basis hq hmass hk p.kinetic_real x.small hu hv' ht ho x.power
    x.large x.start (d.linked q).charge_ceiling (d.linked q).charge_floor
    (hsize.trans_le h.1.high) C hC hc (x.failures r k hk) ?_
  intro t
  rw [hprob]
  refine le_min ((measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one) ?_
  let b := Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic
  exact (measureReal_mono (m.alarms W r (matrixHeat p.G G) hn b k t)).trans (ha hn r k hk t)

end Critical.Shield.Method
