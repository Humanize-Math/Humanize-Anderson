import Critical.NodeObservable
import Critical.NodeSilence
import Critical.JointDifference

/-! Masked observations under the joint refresh law. The Bernoulli
difference of means equals the integral of the signed jump. -/
noncomputable section
namespace Critical.Shield.Method
open Seed Collar PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (i : Cutoff) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)
  {c₀ : ℝ} (e : Schedule c₀) (m₀ u v : ℕ) (t : Fin (r.tiles j).n)
  {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)

theorem measured_difference :
    Measurable (m.difference i r B c d a hn j e m₀ u v t) := by
  let l := m.staged i r B c d a hn j j
  let F (x : Cells.Mask (r.tiles j).n) (z : Tape j × Tape j) := Node.signed l x t z.1 e m₀ u v
  change Measurable (Function.uncurry F)
  apply Seed.joint
  intro x
  exact ((Node.measured_obs e m₀ u v (l.sample (Function.update x t true))).sub
    (Node.measured_obs e m₀ u v (l.sample (Function.update x t false)))).comp
      (measurable_fst : Measurable (Prod.fst : Tape j × Tape j → Tape j))

def actualMean (x : Cells.Mask (r.tiles j).n) :=
  ∫ ω, observation e m₀ ((m.live W φ i r B c d a hn j).sample x).A
    (u+1) (v+1) ω ∂(supply P)

theorem difference_mean (hs : Node.Small e m₀) :
    Cells.mean (Cells.difference (m.actualMean W φ i r B c d a hn j e m₀ u v) t) p₀ =
      ∫ z, m.difference i r B c d a hn j e m₀ u v t (project t z)
        ∂(m.world W φ i r j n hp : Measure (World j (r.tiles j).n)) := by
  let l := m.staged i r B c d a hn j j
  let F (x : Cells.Mask (r.tiles j).n) := observation e m₀ (l.sample x).A (u+1) (v+1)
  have he : m.actualMean W φ i r B c d a hn j e m₀ u v =
      (fun x => ∫ ω, F x (m.data W φ i r j ω) ∂(supply P)) := by
    funext x
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only [F,l]
    rw [observation,observation,nodes,nodes,m.same_sample W φ i r B c d a hn j ω x]
  have hm (x) : Measurable (F x) := Node.measured_obs e m₀ u v _
  rw [he]
  refine (m.world_difference W φ i r j t n hp F hm ?_).symm
  intro x
  refine (integrable_const (1:ℝ)).mono'
    ((hm x).comp (m.data_measurable W φ i r j)).aestronglyMeasurable ?_
  exact ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs]
    exact Node.unit _ e m₀ u v _ hs

end Critical.Shield.Method
