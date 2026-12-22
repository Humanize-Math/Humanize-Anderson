import PaperAlignment.CollarCell
import PaperAlignment.CollarFrame
import Critical.CollarBridge
import Critical.CollarLayouts

/-! Obtain Frame and Zone from the original plateau and agreement on the exterior. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 630000

open LocalAverage

variable {Z : Type} [MeasurableSpace Z] (b c : Sample Z) (ω : Z)
  {q : Radius} {E : Set UnitTorus} {k D t : ℝ} {P : UnitTorusOperator}
  (s : Layout q k) (p : Plateau P q E) (hE : MeasurableSet E)
  (hp : ‖P‖ ≤ 1) (hd : 0 ≤ D)
  (hr : Propagation (c.A ω) q) (hm : Allowance (c.A ω) t k D)
  (hg : Positive (boost (c.A ω) t))

theorem bare_cell_base (c : Sample Z) (ω : Z) : base c ω 0 = c.A ω := by
  ext u : 1
  simp [base]

include hg in
theorem Layout.region_frame (a x : ℝ) (ha : t*(x*a) ≤ 1)
    (he : ∀ u : UnitTorusDomain, High q 1 u → b.A ω u = c.A ω u) :
    ∃ d : Zone (pencil b ω P a 0 x) P t (D+3),
      General.Frame d (s.localZone p hp hd (c.symmetric ω) hr hm)
        (boost (c.A ω) t) s.χ.cut (x*a) (Real.sqrt (1+2*D)) (ShortTest.ShortAt.cellProject E hE) := by
  let r := s.geometry p hp hd (c.symmetric ω) hr hm hg
  have hb : r.Same (b.A ω) := s.same p hp hd (c.symmetric ω) hr hm hg he
  let d := actual b c ω r hb a 0 x
  have h := agrees b c ω r hb a 0 x hp ha hg
  rw [bare_cell_base] at h
  exact ⟨d,h,rfl,boost_diag _ _,fun f => p.cell_bound hE f,
    fun z => s.region_defect p hE z,fun z => s.region_cut p hE (s.θ.cut z)⟩

#print axioms Layout.region_frame
end Critical.Collar
