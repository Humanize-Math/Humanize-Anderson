import PaperAlignment.TracePoint

/-! No matrix, activation law or spectral data needs to be selected a
second time. The unconditional accuracy under EarlyTests is separated
from the statement with variable local approximation accuracy. -/
noncomputable section
namespace Critical.Seed.EarlyTests
open PAM4D FixedMass MeasureTheory Readout Modes
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {L N β B x : ℝ} {q : Plan β} {p : Record.Point N L}
  {r : Mesh q.setup N (micro (L+1) B p.i)}
  {hn : 0 < (⌊p.i.length⌋₊:ℝ)} {f : Paint (Ω × ℝ)}
  (z : EarlyTests (normalProduct P : Measure (Ω × ℝ)) q p.i x
    (sample φ W B p.i p.c p.kinetic) (matrixHeat p.G (matrixCube_of_upper p.symm p.cube))
    r hn f)
  (h : Ready φ W q L B N p.i) (hp : Principal p.kinetic) (hx : |x| ≤ 2*β/1000)

def estimates (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (p : Record.Point N L) (q : Plan β) (f : Paint (Ω × ℝ))
    {τ : ℝ} (r : Mesh q.setup N τ) (a : p.Layers φ W q.setup.C β) (n K : ℝ) : Prop :=
  let μ := (normalProduct P : Measure (Ω × ℝ))
  (1 + ∫ ω, p.projected φ W ω ∂μ) ≤ (q.setup.C+1)*Real.exp (4*β*N) ∧
  (∀ i < r.k, ∀ t ∈ Set.Icc (0:ℝ) 1, Cells.mean
    (traceMean μ (((a.layer i).layer μ).level.Y N)) t ≤ q.setup.C*Real.exp (4*β*N)) ∧
  ∀ σ ∈ Set.Icc (Real.exp (-n)) 1, ∀ m ≤ r.k,
    (∫ ω, nuc (a.start σ 0 ω - a.start σ m ω) ∂μ) ≤
      q.setup.C * (q.setup.loss.K * N^(q.p+4)) * σ⁻¹^2 * Real.exp (4*β*N) *
        (∑ j ∈ Finset.range m, (r.t (j+1))⁻¹ * peak μ ((f.masks r).cell j)) +
      Real.exp (-K*n)

theorem trtransfer {n K : ℝ} (hlen : N ≤ n)
    (hs : ∀ j < r.k, Local (normalProduct P : Measure (Ω × ℝ))
      ((f.flow r hn).layer (sample φ W B p.i p.c p.kinetic) j) ((f.masks r).cell j)
      ((r.tiles j).region (q.R*N)) (q.A N (r.t (j+1))) q.δ
      ((r.t (j+1))^2 * Real.exp (-(K+3)*n))) :
    estimates φ W p q f r
      (z.physical h.1 h.2 hp (point_mass p.size.length p.mass) hx _ (Seed.physical φ W p))
      n K := by
  let d := z.costs h.1 h.2 hp (point_mass p.size.length p.mass) hx _ (Seed.physical φ W p) hs
  exact Record.Point.trace_estimates (p := p) (φ := φ) (W := W) (K := K) d hlen
    (fun j hj => count (r := r) j hj) (fun _ _ => le_rfl)

theorem concrete :
    estimates φ W p q f r
      (z.physical h.1 h.2 hp (point_mass p.size.length p.mass) hx _ (Seed.physical φ W p))
      N 2 := by
  refine z.trtransfer h hp hx le_rfl ?_
  intro j hj
  rw [show -(2+3:ℝ) = -5 by norm_num]
  exact (z.sites j hj).average

end Critical.Seed.EarlyTests
