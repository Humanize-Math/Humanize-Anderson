import PaperAlignment.CollarReference

/-! No Frame, Zone, or choice of inverse in the geometric estimate. -/
noncomputable section
namespace Critical.Collar.Units
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology LocalAverage General
open ShortTest.ShortAt (cellProject)
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] (b b' c : Sample Z) (ω : Z)
  {q : Radius} {E : Set UnitTorus} {k D t σ r g x : ℝ} {P W : UnitTorusOperator}

theorem regional_pair (s : Layout q k) (p : Plateau P q E) (hE : MeasurableSet E)
    (hp : ‖P‖ ≤ 1) (hd : 0 ≤ D)
    (hprop : Propagation (c.A ω) q) (hm : Allowance (c.A ω) t k D)
    (hgap : Positive (boost (c.A ω) t))
    (he : ∀ u : UnitTorusDomain, High q 1 u → b.A ω u = c.A ω u)
    (he' : ∀ u : UnitTorusDomain, High q 1 u → b'.A ω u = c.A ω u)
    (hM : ∀ u, c.A ω (unitTorusDomainConjugation u) = unitTorusL2Conjugation (c.A ω u))
    (hr : 0 < r) (htr : t ≤ r) (ht : 0 < t)
    (hs : 0 < σ) (hW : Dissipative W σ) (hw : RealShift W) (hn : ‖W‖ ≤ 3)
    (hg : 0 < g) (hg' : g ≤ 1) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (f l : UnitTorusL2) (hreal : unitTorusL2Conjugation l = l) :
    ‖⟪l,(scaled b' ω P g t r W x - scaled b ω P g t r W x) f⟫_ℂ‖ ≤
      price D * (t/r)⁻¹ *
        local_size c ω E hE t r W f * local_size c ω E hE t r W l *
        (loss W σ ^ 3 + ‖localQ b' ω P g t r W x‖ + ‖localQ b ω P g t r W x‖) := by
  obtain ⟨ha,hu⟩ := displacement_small ht hg hg' hx
  obtain ⟨d,h⟩ := s.region_frame b c ω p hE hp hd hprop hm hgap (g/t) x hu he
  obtain ⟨d',h'⟩ := s.region_frame b' c ω p hE hp hd hprop hm hgap (g/t) x hu he'
  have hinv := (anchorR_spec c ω hr hs hW).1
  exact paired b b' ω hr htr hs hW hw ht hg (by positivity) (Real.sqrt_nonneg _)
    hp hn ha hu hM (cell_real hE) _ d d' h h' hreal
    ⟨_,hinv.inDomain f⟩ ⟨_,hinv.inDomain l⟩ (hinv.apply_inverse f) (hinv.apply_inverse l)

#print axioms regional_pair
end Critical.Collar.Units
