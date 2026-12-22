import Critical.NodeEquality
import Critical.NodeTrial

/-! Part II, §19. Inside each physical layer keep the absolute displacement
from its own empty mask. This gives a telescoping bound in L¹. -/
noncomputable section
namespace Critical.Readout.ExtraLift

theorem Collar.dominate {J F : ℝ → ℝ} {t h g A : ℝ}
    (p : Collar J t h g A) (hl : ∀ y, F y ≤ J y) : Nonempty (Collar F t h g A) :=
  ⟨{p with pair := p.pair.mono fun _ hy => (hl _).trans hy}⟩

end Critical.Readout.ExtraLift

namespace Critical.Shield.Method
open Seed Collar PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance singleLayerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (i : Cutoff) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)
  {c₀ : ℝ} (e : Schedule c₀) (m₀ u v : ℕ) (t : Fin (r.tiles j).n)
  {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)


def relative (l : CutLayer (Tape j) (r.tiles j).n) (x : Cells.Mask (r.tiles j).n)
    (ω : Tape j) :=
  |observation e m₀ (l.sample x).A (u+1) (v+1) ω -
   observation e m₀ (l.sample (fun _ => false)).A (u+1) (v+1) ω|

def relativeDelta (z : Experiment j (r.tiles j).n) :=
  let l := m.staged i r B c d a hn j j
  relative r j e m₀ u v l (Function.update z.1 t true) z.2.1 -
    relative r j e m₀ u v l (Function.update z.1 t false) z.2.1

theorem relative_le (z : Experiment j (r.tiles j).n) :
    |m.relativeDelta i r B c d a hn j e m₀ u v t z| ≤
      |m.difference i r B c d a hn j e m₀ u v t z| := by
  unfold relativeDelta difference relative Node.signed
  dsimp only
  exact (abs_abs_sub_abs_le _ _).trans_eq (congrArg abs (sub_sub_sub_cancel_right _ _ _))

theorem measurable_relative (l : CutLayer (Tape j) (r.tiles j).n)
    (x : Cells.Mask (r.tiles j).n) :
    Measurable (relative r j e m₀ u v l x) :=
  continuous_abs.measurable.comp ((Node.measured_obs e m₀ u v (l.sample x)).sub
    (Node.measured_obs e m₀ u v (l.sample (fun _ => false))))

theorem measured_relative_delta :
    Measurable (m.relativeDelta i r B c d a hn j e m₀ u v t) := by
  let l := m.staged i r B c d a hn j j
  let F (x : Cells.Mask (r.tiles j).n) (z : Tape j × Tape j) :=
    relative r j e m₀ u v l (Function.update x t true) z.1 -
      relative r j e m₀ u v l (Function.update x t false) z.1
  change Measurable (Function.uncurry F)
  apply Seed.joint
  intro x
  exact ((measurable_relative r j e m₀ u v l _).sub
    (measurable_relative r j e m₀ u v l _)).comp
      (measurable_fst : Measurable (Prod.fst : Tape j × Tape j → Tape j))

def actualRelative (x : Cells.Mask (r.tiles j).n) :=
  let l := m.live W φ i r B c d a hn j
  ∫ ω, |observation e m₀ (l.sample x).A (u+1) (v+1) ω -
    observation e m₀ (l.sample (fun _ => false)).A (u+1) (v+1) ω| ∂(supply P)

theorem relative_difference_mean (hs : Node.Small e m₀) :
    Cells.mean (Cells.difference (m.actualRelative W φ i r B c d a hn j e m₀ u v) t) p₀ =
      ∫ z, m.relativeDelta i r B c d a hn j e m₀ u v t (project t z)
        ∂(m.world W φ i r j n hp : Measure (World j (r.tiles j).n)) := by
  let l := m.staged i r B c d a hn j j
  let F := relative r j e m₀ u v l
  have he : m.actualRelative W φ i r B c d a hn j e m₀ u v =
      (fun x => ∫ ω, F x (m.data W φ i r j ω) ∂(supply P)) := by
    funext x
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only [F,l,relative,observation,nodes]
    rw [m.same_sample W φ i r B c d a hn j ω x,
      m.same_sample W φ i r B c d a hn j ω (fun _ => false)]
  have hm (x) : Measurable (F x) := measurable_relative r j e m₀ u v l x
  rw [he]
  refine (m.world_difference W φ i r j t n hp F hm ?_).symm
  intro x
  refine (integrable_const (2:ℝ)).mono'
    ((hm x).comp (m.data_measurable W φ i r j)).aestronglyMeasurable ?_
  refine ae_of_all _ fun ω => ?_
  unfold F relative
  rw [Real.norm_eq_abs,abs_abs]
  exact (abs_sub _ _).trans ((add_le_add (Node.unit _ e m₀ u v _ hs)
    (Node.unit _ e m₀ u v _ hs)).trans_eq (by norm_num))

end Critical.Shield.Method
