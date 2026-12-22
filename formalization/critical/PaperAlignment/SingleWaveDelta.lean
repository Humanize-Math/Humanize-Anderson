import PaperAlignment.SingleWaveSite
import PaperAlignment.SingleRelative

/-! Part II, §19. Shift the absolute displacement from the empty mask to
the world where a single cell is refreshed, for an arbitrary real test. -/
noncomputable section
namespace Critical.Shield.Method
open Seed Collar PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance singleWaveDeltaFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 780000

variable (f₀ : RealVector)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (i : Cutoff) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)
  {c₀ : ℝ} (e : Schedule c₀) (m₀ u v : ℕ) (t : Fin (r.tiles j).n)
  {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)


def waveRelative (l : CutLayer (Tape j) (r.tiles j).n) (x : Cells.Mask (r.tiles j).n)
    (ω : Tape j) :=
  |waveObs f₀ e m₀ (l.sample x).A (u+1) (v+1) ω -
   waveObs f₀ e m₀ (l.sample (fun _ => false)).A (u+1) (v+1) ω|

def waveDelta (z : Experiment j (r.tiles j).n) :=
  let l := m.staged i r B c d a hn j j
  waveRelative f₀ r j e m₀ u v l (Function.update z.1 t true) z.2.1 -
    waveRelative f₀ r j e m₀ u v l (Function.update z.1 t false) z.2.1

theorem waveRelative_le (z : Experiment j (r.tiles j).n) :
    |m.waveDelta f₀ i r B c d a hn j e m₀ u v t z| ≤
      |m.waveDifference f₀ i r B c d a hn j e m₀ u v t z| := by
  unfold waveDelta waveDifference waveRelative Node.waveSigned
  dsimp only
  exact (abs_abs_sub_abs_le _ _).trans_eq (congrArg abs (sub_sub_sub_cancel_right _ _ _))

theorem measurable_waveRelative (l : CutLayer (Tape j) (r.tiles j).n)
    (x : Cells.Mask (r.tiles j).n) :
    Measurable (waveRelative f₀ r j e m₀ u v l x) :=
  continuous_abs.measurable.comp ((Node.measured_wave f₀ e m₀ u v (l.sample x)).sub
    (Node.measured_wave f₀ e m₀ u v (l.sample (fun _ => false))))

theorem measured_waveRelative_delta :
    Measurable (m.waveDelta f₀ i r B c d a hn j e m₀ u v t) := by
  let l := m.staged i r B c d a hn j j
  let F (x : Cells.Mask (r.tiles j).n) (z : Tape j × Tape j) :=
    waveRelative f₀ r j e m₀ u v l (Function.update x t true) z.1 -
      waveRelative f₀ r j e m₀ u v l (Function.update x t false) z.1
  change Measurable (Function.uncurry F)
  apply Seed.joint
  intro x
  exact ((measurable_waveRelative f₀ r j e m₀ u v l _).sub
    (measurable_waveRelative f₀ r j e m₀ u v l _)).comp
      (measurable_fst : Measurable (Prod.fst : Tape j × Tape j → Tape j))

def actualWave (x : Cells.Mask (r.tiles j).n) :=
  let l := m.live W φ i r B c d a hn j
  ∫ ω, |waveObs f₀ e m₀ (l.sample x).A (u+1) (v+1) ω -
    waveObs f₀ e m₀ (l.sample (fun _ => false)).A (u+1) (v+1) ω| ∂(supply P)

theorem waveRelative_difference_mean (hs : Node.Small e m₀) :
    Cells.mean (Cells.difference (m.actualWave f₀ W φ i r B c d a hn j e m₀ u v) t) p₀ =
      ∫ z, m.waveDelta f₀ i r B c d a hn j e m₀ u v t (project t z)
        ∂(m.world W φ i r j n hp : Measure (World j (r.tiles j).n)) := by
  let l := m.staged i r B c d a hn j j
  let F := waveRelative f₀ r j e m₀ u v l
  have he : m.actualWave f₀ W φ i r B c d a hn j e m₀ u v =
      (fun x => ∫ ω, F x (m.data W φ i r j ω) ∂(supply P)) := by
    funext x
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only [F,l,waveRelative,waveObs,nodes]
    rw [m.same_sample W φ i r B c d a hn j ω x,
      m.same_sample W φ i r B c d a hn j ω (fun _ => false)]
  have hm (x) : Measurable (F x) := measurable_waveRelative f₀ r j e m₀ u v l x
  rw [he]
  refine (m.world_difference W φ i r j t n hp F hm ?_).symm
  intro x
  refine (integrable_const (2:ℝ)).mono'
    ((hm x).comp (m.data_measurable W φ i r j)).aestronglyMeasurable ?_
  refine ae_of_all _ fun ω => ?_
  unfold F waveRelative
  rw [Real.norm_eq_abs,abs_abs]
  exact (abs_sub _ _).trans ((add_le_add (Node.waveUnit f₀ _ e m₀ u v _ hs)
    (Node.waveUnit f₀ _ e m₀ u v _ hs)).trans_eq (by norm_num))

end Critical.Shield.Method
