import Critical.SeedLocal

/-! Every local comparison concerns a deterministic radius and a
single physical mask. The endpoint construction in §6 needs no further
spectral or counting hypotheses. -/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Modes Readout
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 630000

variable {β N L B c x : ℝ} {i : Cutoff} {q : Plan β}
  {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]

structure Tests (μ : Measure Z) [IsProbabilityMeasure μ] (q : Plan β)
    (i : Cutoff) (x : ℝ) (b : Sample Z) (a : RealAxis.HeatSymbol)
    (r : Mesh q.setup N (micro L B i)) (hn : 0 < (⌊i.length⌋₊:ℝ))
    (p : Paint Z) : Prop where
  boxes : ∀ ω, (p.flow r hn).Geometry b ω a
  sites : ∀ j < r.k, OneSite μ q i x r j
    ((p.flow r hn).layer b j) ((p.masks r).cell j)

def Tested (μ : Measure Z) [IsProbabilityMeasure μ] (q : Plan β)
    (L B N : ℝ) (i : Cutoff) (x : ℝ) (b : Sample Z) (a : RealAxis.HeatSymbol) : Prop :=
  ∀ (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i)),
    ∃ p : Paint Z, Tests μ q i x b a r hn p

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {G : KineticMatrix} {hG : matrixCube G (1/8)} {d : Kinetic}

theorem Tests.comparisons {r : Mesh q.setup N (micro L B i)}
    {hn : 0 < (⌊i.length⌋₊:ℝ)} {p : Paint (Ω × ℝ)}
    (z : Tests (normalProduct P : Measure (Ω × ℝ)) q i x
      (sample φ W B i c d) (matrixHeat G hG) r hn p)
    (h : Start φ W q.setup L B N i)
    (hv : q.setup.potential/micro L B i ≤ Real.exp (6*N))
    (hp : Principal d) (hm : |c-1| ≤ L/i.ε^2) (hx : |x| ≤ 2*β/1000) :
    (p.flow r hn).Comparisons (sample φ W B i c d)
      (normalProduct P : Measure (Ω × ℝ)) := by
  intro j hj t ht
  have hN : 1 ≤ N := by linarith only [h.good.1.2.1]
  refine (z.sites j hj).comparison (L := (p.flow r hn).layer (sample φ W B i c d))
    hj ht hN rfl rfl (micro_bottom h.hl h.hb h.bottom h.high) ?_ ?_
  · intro ω
    exact ⟨(p.flow r hn).run _ ω hp (h.clipped hm d ω) h.good (z.boxes ω),hv⟩
  · have hd : 0 ≤ deviation i x (micro L B i) (r.t (j+1)) := (Real.exp_pos _).le
    exact active r j hj h.hl h.hb h.low h.high h.offset hx
      ⟨le_min zero_le_one hd,min_le_left _ _⟩ (min_le_right _ _)

theorem Tested.layers
    (z : Tested (normalProduct P : Measure (Ω × ℝ)) q L B N i x
      (sample φ W B i c d) (matrixHeat G hG))
    (h : Start φ W q.setup L B N i)
    (hv : q.setup.potential/micro L B i ≤ Real.exp (6*N))
    (hp : Principal d) (hm : |c-1| ≤ L/i.ε^2) (hx : |x| ≤ 2*β/1000)
    (A : Ω × ℝ → Hamiltonian) (ha : ∀ ω, ∀ u : UnitTorusDomain,
      A ω u = d.D u + fixedMassPerturbation i.strength i.ε (c-1)
        (Resampling.field φ W i ω) (u:UnitTorusL2)) :
    Nonempty (Insertions (normalProduct P : Measure (Ω × ℝ)) A N q.setup.C β) := by
  obtain ⟨r⟩ := h.grid_exists
  obtain ⟨p,hp'⟩ := z h.good.2.1.1 r
  exact ⟨h.insertions (p.flow r _) hp hm hp'.boxes (hp'.comparisons h hv hp hm hx) A ha⟩

end Critical.Seed
