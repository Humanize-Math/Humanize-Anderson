import PaperAlignment.SingleWavePlan

/-! Prefix insertion estimates with the earlier wave stopping radius. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass NNReal
local instance singleWaveRecordedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 750000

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
theorem wave_record (f₀ : RealVector) (e : d.Wave)
    (he : Collar.Node.Small e.scheme j) (basis : m.ReadyBasis φ (L+1) B)
    (x : m.NodeRange W φ d q (L+1) B j p.i)
    (u : ℕ) (hu : u ∈ Finset.range d.s.n) (v : ℕ) (hv' : v ∈ Finset.range d.s.n)
    (k : ℕ) (hk : k < r.k) (ht : r.t (k+1) ≤ (e.scheme.d j)^2) :
    let a := recordedLayers W φ d q m p h hv ha hf hs r
    ∃ o : ActiveRadius e.scheme.β (scale j), ∀ p₀ ∈ Set.Icc (0:ℝ) 1,
      Nonempty (WaveMask f₀ (show (d.linked q).Wave from ⟨e.beta⟩).activity j o
        (waveMean f₀ e.scheme j (normalProduct (Seed.product P)) a k (u+1) (v+1)) p₀) := by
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
  have hw : o.w ≤ e.scheme.d j := le_of_sq_le_sq (ho.trans_le ht) (e.scheme.hd j).le
  let a' : ActiveRadius e.scheme.β (scale j) := {
    o with
    defect := by
      change |o.x| ≤ 2*(2*d.s.β)/1000
      linarith only [o.defect,d.positive]
    radius := ⟨o.radius.1,hw⟩
    location := by
      change Real.log (1/o.w) - (2*d.s.β)*scale j/20 ≤ _
      linarith only [o.location,mul_pos d.positive (scale_pos j)] }
  let e' : (d.linked q).Wave := ⟨e.beta⟩
  let G := matrixCube_of_upper p.symm p.cube
  have hmass := point_mass p.size.length p.mass
  have hq := principal_of_valid d q p hv
  refine ⟨a',?_⟩
  refine m.wave_layer f₀ W φ p.i r p.c hn k e.scheme u v e'.activity a' G
    h.1.hl h.1.hb x.grid basis hq hmass hk p.kinetic_real he hu hv' ht ho x.power
    x.large x.start e'.ceiling (d.linked q).charge_floor
    (hsize.trans_le h.1.high) C hC hc (x.failures r k hk) ?_
  intro t
  change _ ≤ o.p
  rw [hprob]
  refine le_min ((measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one) ?_
  let b := Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic
  exact (measureReal_mono (m.alarms W r (matrixHeat p.G G) hn b k t)).trans (ha hn r k hk t)

end Critical.Shield.Method
