import Critical.LoopReading
import Critical.StripPaired

/-! The two readings are combined without imposing compatibility of
their finite parts. The Fourier estimate supplies the same ratio B
for both endpoints, over the whole family of paths. -/
noncomputable section
namespace Critical.Trajectory
open Filter MeasureTheory Set TwoLoop Modes FixedMass
open scoped Topology
set_option maxHeartbeats 320000

variable {N M K t J β δ B : ℝ} {e f : Endpoint} {G Q : KineticMatrix}
    {x : Body} {m : UnitTorusMollifier}

namespace StripChain
variable {L : ℝ} {p : StripChain Body (-L) (-N)} {j : ℕ} {U : ℕ → ℝ → Prop} {r : Rules}

def LowerPair (p : StripChain Body (-L) (-N)) (m : UnitTorusMollifier)
    (r : Rules) (x : Body) (U : ℕ → ℝ → Prop) (j : ℕ) (t : ℝ) : Prop :=
  ∃ e f : Endpoint,
    Body.AtPoint e L x ∧ Body.AtPoint f (-t) (p.piece x j t) ∧
    LowerReading m e x r.K N r.δ ∧ LowerReading m f (p.piece x j t) r.K N r.δ ∧
    e.run.time e.run.n = f.run.time f.run.n ∧
    p.Observe x U r.K N r.δ r.c j t (e.run.value e.run.n) (f.run.value f.run.n)

theorem LowerPair.paired (h : p.LowerPair m r x U j t)
    (hc : Calibrate m B N r.K r.δ) (hb : β ≤ 1) (hx : Body.Safe β J L x)
    (hz : Body.Safe β J (-t) (p.piece x j t)) (hj : j < p.n) (ht : t ∈ p.arc j) :
    p.Paired r x U j t := by
  obtain ⟨e,f,he,hf,h₁,h₂,hh,ho⟩ := h
  obtain ⟨hl,hu⟩ := sizes hj ht
  exact ⟨e.adjust B,f.adjust B,⟨he.length,he.clock,he.variance⟩,⟨hf.length,hf.clock,hf.variance⟩,
    hc (hl.trans hu) hb hx he h₁,hc hl hb hz hf h₂,hh,
    Chart.FiniteTest.common (B := B) (zero_le_one.trans r.basic.1) rfl rfl,ho⟩

end StripChain
end Critical.Trajectory
