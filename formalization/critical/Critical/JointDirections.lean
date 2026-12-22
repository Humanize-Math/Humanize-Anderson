import Critical.JointHeld
import Critical.JointPairs

/-! Physical means for the two-path test. A choice of radial mesh
is fixed before varying the mass. Outside the physical interval we
extend the mean by the values at the two endpoints. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Readout Shield Shield.Method Modes
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {u : ℝ} (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)

def RadialChoice : Type :=
  ∀ (j : ℕ) (i : Cutoff),
    Nonempty (Seed.Mesh s.setup (scale j) (Seed.micro (q.L+1) B i)) →
      Seed.Mesh s.setup (scale j) (Seed.micro (q.L+1) B i)

def radialChoice : q.RadialChoice d B s := fun _ _ h => Classical.choice h

def massExtension (i : Cutoff) (c : ℝ) : ℝ :=
  let e := (q.L+1)/i.ε^2
  1 + max (-e) (min (c-1) e)

theorem massExtension_eq {i : Cutoff} {c : ℝ} (hc : |c-1| ≤ (q.L+1)/i.ε^2) :
    q.massExtension i c = c := by
  obtain ⟨ha,hb⟩ := abs_le.mp hc
  unfold massExtension
  dsimp only
  rw [min_eq_left hb,max_eq_right ha]
  ring

variable (mesh : q.RadialChoice d B s) (align : ℕ → Record.Box → Record.Box → ℝ)

def physicalMean (j : ℕ) (i : Cutoff) (G : KineticMatrix) (c : ℝ) : ℝ :=
  if h : Nonempty (Seed.Mesh s.setup (scale j) (Seed.micro (q.L+1) B i)) ∧
      0 < (⌊i.length⌋₊:ℝ) ∧ matrixCube G (1/8) then
    ((d.s.data j).K⁻¹)^2 *
      (m.rawMean W φ i (mesh j i h.1) B (q.massExtension i c) (matrixKinetic G h.2.2)
        (matrixHeat G h.2.2) h.2.1 d.s j - (d.s.data j).K)
  else 0

def physicalDirections : PairDirections where
  β := d.s.β
  positive := s.setup.beta
  mean := q.physicalMean φ W d B s m mesh
  align := align

theorem physicalDirections_eq (hB : 0 < B) :
    ∀ᶠ j in atTop, ∀ p : Record.Point (scale j) q.L,
      ∃ (r : Seed.Mesh s.setup (scale j) (Seed.micro (q.L+1) B p.i))
        (hn : 0 < (⌊p.i.length⌋₊:ℝ)),
        signedMean ((q.physicalDirections φ W d B s m mesh align).β*scale j)
          ((q.physicalDirections φ W d B s m mesh align).mean j p.i p.G) p.c =
          recordedValue W φ d s m p r hn := by
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop (8*(q.L+1+B+1)+2))] with j hj
  intro p
  have hr := Seed.mesh s.setup (add_nonneg q.hL zero_le_one) hB hj
    p.size.length.ge (p.size.length.le.trans (by linarith only [scale_pos j]))
  have hn : 0 < (⌊p.i.length⌋₊:ℝ) := by
    linarith only [Nat.lt_floor_add_one p.i.length,p.size.length,hj,q.hL,hB]
  have hG := matrixCube_of_upper p.symm p.cube
  refine ⟨mesh j p.i hr,hn,?_⟩
  dsimp only [physicalDirections,signedMean,physicalMean]
  rw [dif_pos ⟨hr,hn,hG⟩,q.massExtension_eq (Seed.point_mass p.size.length p.mass)]
  rfl

variable {q φ W d B s m mesh align}

theorem JointPaths.heldIdentifies (h : q.JointPaths φ (Seed.copy W 0) u
    (q.physicalDirections φ W d B s m mesh align)) (hB : 0 < B) :
    q.HeldIdentifies φ W u d B s m := by
  obtain ⟨σ,hσ,hp⟩ := h.diagonal
  refine ⟨σ,hσ,?_⟩
  intro R hR
  obtain ⟨A,hA,hh⟩ := hp R hR
  refine ⟨A,hA,?_⟩
  filter_upwards [hh,q.physicalDirections_eq φ W d B s m mesh align hB] with j hj ht
  filter_upwards [hj] with i hi
  intro a ha _
  obtain ⟨r,hr,he⟩ := ht (q.Mark i a j)
  refine ⟨r,hr,?_⟩
  rw [← he]
  exact hi a ha

theorem JointPaths.approx (h : q.JointPaths φ (Seed.copy W 0) u
    (q.physicalDirections φ W d B s m mesh align)) (hB : 0 < B) :
    q.ApproxIdentifies φ W u d B s m := (h.heldIdentifies hB).approx

end Critical.Trajectory.Chart
