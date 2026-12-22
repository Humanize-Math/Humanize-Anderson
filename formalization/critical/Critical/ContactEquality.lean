import Critical.ContactComparison
import Critical.JointDifference

/-! The signed change has the first marginal of the same exchange
coupling used for the absolute nuclear charge. -/
noncomputable section
namespace Critical.Shield.Method
open Seed Collar PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 360000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (i : Cutoff) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)
  (T : UnitTorusOperator) (f : UnitTorusL2) (t : Fin (r.tiles j).n)
  {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)
open Trajectory.FirstContact

variable (hT : HeatProfile T) (hg : 0 < coupling i.strength i.ε)
include hT hg

theorem measured_score :
    Measurable (m.scoreDifference i r B c d a hn j T f t) := by
  let l := m.staged i r B c d a hn j j
  let F (x : Cells.Mask (r.tiles j).n) (z : Tape j × Tape j) :=
    scoreJump l x t z.1 T f (coupling i.strength i.ε)
  change Measurable (Function.uncurry F)
  apply Seed.joint
  intro x
  exact ((hT.measured hg f (l.sample (Function.update x t true))).sub
    (hT.measured hg f (l.sample (Function.update x t false)))).comp
      (measurable_fst : Measurable (Prod.fst : Tape j × Tape j → Tape j))

theorem score_mean :
    Cells.mean (Cells.difference (maskedScore (normalProduct (Seed.product P))
      (m.live W φ i r B c d a hn j) T (coupling i.strength i.ε) f) t) p₀ =
      ∫ z, m.scoreDifference i r B c d a hn j T f t (project t z)
        ∂(m.world W φ i r j n hp : Measure (World j (r.tiles j).n)) := by
  let l := m.staged i r B c d a hn j j
  let F (x : Cells.Mask (r.tiles j).n) := scalarValue T (coupling i.strength i.ε) f (l.sample x)
  have he : maskedScore (normalProduct (Seed.product P)) (m.live W φ i r B c d a hn j)
      T (coupling i.strength i.ε) f =
      (fun x => ∫ ω, F x (m.data W φ i r j ω) ∂(supply P)) := by
    funext x
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    change scalarValue T (coupling i.strength i.ε) f ((m.live W φ i r B c d a hn j).sample x) ω =
      scalarValue T (coupling i.strength i.ε) f ((m.staged i r B c d a hn j j).sample x) (m.data W φ i r j ω)
    rw [scalarValue,scalarValue,twoEntry,twoEntry,Trajectory.FirstContact.two,
      Trajectory.FirstContact.two,m.same_sample W φ i r B c d a hn j ω x]
  have hm (x) : Measurable (F x) := hT.measured hg f _
  rw [he]
  refine (m.world_difference W φ i r j t n hp F hm ?_).symm
  intro x
  refine (integrable_const (1:ℝ)).mono'
    ((hm x).comp (m.data_measurable W φ i r j)).aestronglyMeasurable ?_
  exact ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs]
    exact hT.score_bound hg f _ _

end Critical.Shield.Method
