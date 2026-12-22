import Critical.SeedFlow
import Critical.SeedStart
import Critical.SeedOperator
import Critical.SeedCut
import Critical.SeedInactive

/-! All radii are prescribed before the cell tests are made. The
microscopic clip and all changes are defined on one common sample. -/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Modes Readout
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {n : ℕ} {β τ : ℝ} {s : Setup β}
  {N L B c : ℝ} {i : Cutoff} {d : Kinetic}

def CellsData.dose (b : CellsData Z n) {t : ℝ} (ht : 0 < t) : Dose Z n t where
  χ := χ t
  measurable := χ_measurable t
  range := χ_range t
  inner := χ_inner ht
  outer := χ_outer ht
  K := b.K
  mask := b.mask
  empty := b.empty
  meas := b.meas

structure Masks (Z : Type) [MeasurableSpace Z] where
  cells : ℕ → ℕ
  cell : ∀ j, CellsData Z (cells j)

def Masks.flow (m : Masks Z) (r : Mesh s N τ) {n : ℝ} (hn : 0 < n) : Flow Z r n where
  hn := hn
  cells := m.cells
  dose j := (m.cell j).dose (r.pos (j+1))

theorem Masks.full (m : Masks Z) (r : Mesh s N τ) {n : ℝ} (hn : 0 < n)
    (b : Sample Z) (j : ℕ) (ω : Z) :
    (((m.flow r hn).layer b j).full ω).K = Screen.multiplication ((m.cell j).m ω) :=
  (m.cell j).full ω

def Flow.Comparisons {r : Mesh s N τ} {n : ℝ} (f : Flow Z r n) (b : Sample Z)
    (μ : Measure Z) [IsFiniteMeasure μ] : Prop :=
  ∀ j < r.k, ∀ t ∈ Set.Icc (0:ℝ) 1,
    s.loss.Comparison β N (r.t (j+1))
      (traceMean μ ((((f.layer b j).layer μ).level).Y N))
      (siteMean μ (((f.layer b j).layer μ).level).R) t

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

def Start.insertions (h : Start φ W s L B N i)
    {r : Mesh s N (micro L B i)} (f : Flow (Ω × ℝ) r ⌊i.length⌋₊)
    {G : KineticMatrix} {hG : matrixCube G (1/8)}
    (hp : Principal d) (hm : |c-1| ≤ L/i.ε^2)
    (hg : ∀ ω, f.Geometry (sample φ W B i c d) ω (matrixHeat G hG))
    (ht : f.Comparisons (sample φ W B i c d) (normalProduct P : Measure (Ω × ℝ)))
    (A : Ω × ℝ → Hamiltonian) (ha : ∀ ω, ∀ u : UnitTorusDomain,
      A ω u = d.D u + fixedMassPerturbation i.strength i.ε (c-1)
        (Resampling.field φ W i ω) (u:UnitTorusL2)) :
    Insertions (normalProduct P : Measure (Ω × ℝ)) A N s.C β where
  k := r.k
  cells := f.cells
  layer := f.layer (sample φ W B i c d)
  bad := changed φ W B i
  measurable := bad_measurable φ W B i
  rare := h.price
  initial := by
    refine ae_of_all _ fun ω hω => ?_
    have he : clampedPotential B i.strength i.ε (Resampling.field φ W i ω) =
        rawPotential i.strength i.ε (Resampling.field φ W i ω) :=
      not_ne_iff.mp hω
    rw [f.start]
    exact LinearMap.ext (fun u => by rw [Sample.apply,ha,agrees φ W i c d ω he]; rfl)
  H := s.H
  D := Real.exp (2*β*N)
  hH := le_max_left _ _
  hD := (endpoint s.beta (by linarith only [h.good.1.2.1] : 0 < N) s.small).1
  last := le_rfl
  amplitude := le_max_right _ _
  δ := s.δ
  B := s.potential
  aux := ⟨s.pos,s.bound⟩
  prefactor := le_max_right _ _
  finish := ae_of_all _ fun ω =>
    ⟨f.run _ ω hp (h.clipped hm d ω) h.good (hg ω)⟩
  loss := s.loss
  ready := h.good.1
  count := r.count
  budget := ht

end Critical.Seed
