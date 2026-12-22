import PaperAlignment.SingleWaveFace

/-! Simultaneous construction of all unit test estimates at the wave cap. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass NNReal
local instance singleWaveSampleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem coupled_wave (e : d.Wave) (hs : e.scheme.r j = d.s.r j)
    (he : Collar.Node.Small e.scheme j) (u₀ : SectionAt r)
    (hu₀ : u₀.s = (2*d.s.β)*scale j) (ha' : Available W φ d q m p B) (hv' : RecordValid d q p)
    (ht : RecordBound W φ d q m p B) :
    ∃ (a : p.Layers φ (Seed.copy W 0) (d.linked q).C (d.linked q).s.β)
      (b : LocalReading (d.linked q) p a
        (recordedValue W φ d q m p r ha'.layers.1.good.2.1.1)),
      b.m < u₀.k ∧ u₀.k ≤ a.k ∧
      (∀ j', u₀.k = j'+1 → (a.layer j').t ≤ (e.scheme.d j)^2 ∧
        (e.scheme.d j)^2 ≤ (1+10*a.δ/2)*(a.layer j').t) ∧
      (∀ l ω, Collar.Node.Reflects ((a.layer l).start.A ω)) ∧
      (a.layer u₀.k).start.A = (m.live W φ p.i r B p.c p.kinetic (Readout.reference p)
        ha'.layers.1.good.2.1.1 u₀.k).start.A ∧
      ∀ f₀ : RealVector, ∀ u ∈ Finset.range d.s.n, ∀ v ∈ Finset.range d.s.n,
      ∀ l, b.m ≤ l → l < u₀.k → ∃ o : ActiveRadius e.scheme.β (scale j),
      ∀ t ∈ Set.Icc (0:ℝ) 1, Nonempty (WaveMask f₀ (show (d.linked q).Wave from ⟨e.beta⟩).activity j o
        (waveMean f₀ e.scheme j (normalProduct (Seed.product P)) a l (u+1) (v+1)) t) := by
  let hf' := ha'.aux hv'
  let hs' := ha'.range.grid.fits
  let a := recordedLayers W φ d q m p ha'.layers hv' ht hf' hs' r
  obtain ⟨b,hm,hl,_⟩ := read_prefix W φ d q m p ha'.layers hv' ht hf' hs' r ha'.separated
  refine ⟨a,b.finish ⟨?_,?_⟩,e.face r hm hl hs u₀ hu₀,u₀.stop,?_,?_,rfl,?_⟩
  · rfl
  · intro u hu v hvl k _ hk
    exact masked_record W φ d q m p ha'.layers hv' ht hf' hs' r ha'.basis ha'.range u hu v hvl k hk
  · intro j' hj'
    have hh := e.face_time r u₀ hu₀
    rw [hj'] at hh
    exact hh
  · intro l ω
    have hh := m.reflects p.i r B p.c p.kinetic (Readout.reference p)
      ha'.layers.1.good.2.1.1 l p.kinetic_real (fun _ => false) (m.data W φ p.i r l ω)
    rw [m.same_sample W φ p.i r B p.c p.kinetic (Readout.reference p)
      ha'.layers.1.good.2.1.1 l ω, CutLayer.sample_empty] at hh
    exact hh
  · intro f₀ u hu v hvl k _ hk
    exact wave_record W φ d q m p ha'.layers hv' ht hf' hs' r f₀ e he ha'.basis ha'.range u hu v hvl k
      (hk.trans_le u₀.stop) ((r.increasing hk u₀.stop).trans (e.face_time r u₀ hu₀).1)

end Critical.Shield.Method
