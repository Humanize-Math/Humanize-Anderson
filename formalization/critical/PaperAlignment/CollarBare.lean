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

def scalar_size (c : Sample Z) (ω : Z) (E : Set UnitTorus) (hE : MeasurableSet E)
    (t r σ : ℝ) (f : UnitTorusL2) :=
  reduced (cellProject E hE) (t/r) (anchorR c ω r (scalar σ) f) f

theorem regional_scalar (s : Layout q k) (p : Plateau P q E) (hE : MeasurableSet E)
    (hp : ‖P‖ ≤ 1) (hd : 0 ≤ D)
    (hprop : Propagation (c.A ω) q) (hm : Allowance (c.A ω) t k D)
    (hgap : Positive (boost (c.A ω) t))
    (he : ∀ u : UnitTorusDomain, High q 1 u → b.A ω u = c.A ω u)
    (he' : ∀ u : UnitTorusDomain, High q 1 u → b'.A ω u = c.A ω u)
    (hM : ∀ u, c.A ω (unitTorusDomainConjugation u) = unitTorusL2Conjugation (c.A ω u))
    (hr : 0 < r) (htr : t ≤ r) (ht : 0 < t)
    (hs : 0 < σ) (hn : σ ≤ 1)
    (hg : 0 < g) (hg' : g ≤ 1) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (f l : UnitTorusL2) (hreal : unitTorusL2Conjugation l = l) :
    ‖⟪l,(scaled b' ω P g t r (scalar σ) x - scaled b ω P g t r (scalar σ) x) f⟫_ℂ‖ ≤
      (1920*((D+3)+2)^2 * Frame.cost (D+3) (Real.sqrt (1+2*D)) ^ 2) * (t/r)⁻¹ *
        scalar_size c ω E hE t r σ f * scalar_size c ω E hE t r σ l *
        (8 + ‖localQ b' ω P g t r (scalar σ) x‖ + ‖localQ b ω P g t r (scalar σ) x‖) := by
  obtain ⟨ha,hu⟩ := displacement_small ht hg hg' hx
  obtain ⟨d,h⟩ := s.region_frame b c ω p hE hp hd hprop hm hgap (g/t) x hu he
  obtain ⟨d',h'⟩ := s.region_frame b' c ω p hE hp hd hprop hm hgap (g/t) x hu he'
  have hinv := (anchorR_spec c ω hr hs (scalar_facts hs).1).1
  exact scalar_paired b b' ω hr htr hs ht hg (by positivity) (Real.sqrt_nonneg _)
    hp hn ha hu hM (cell_real hE) _ d d' h h' hreal
    ⟨_,hinv.inDomain f⟩ ⟨_,hinv.inDomain l⟩ (hinv.apply_inverse f) (hinv.apply_inverse l)

#print axioms regional_scalar
end Critical.Collar.Units
