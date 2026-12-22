import PaperAlignment.KineticPhysicalSolution
import Critical.AlarmRepairLimit
import PaperAlignment.KineticRays

/-! A physical weak equation at one input suffices for the exclusion argument. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Seed
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance expansionSeriesBaseUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100



variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {e V : EuclideanRealL2} {J : ℝ}

variable {F : KineticMatrix} (h : F.det ≠ 0) (x : Series v z)


def earlierInput (e : H) (d : ℕ) := correction h (x.positive d) e

def earlierMark (e : H) (d : ℕ) :=
  ⟪earlierInput h x e d,x.S (d+1) (earlierInput h x e d)⟫_ℝ

structure IdentifiedRay (V e : H) (J : ℝ) : Prop where
  now : Nonempty (PhysicalSolution h V (x.R 0 ((1/100:ℝ) • e)) ((1/100:ℝ) • e) zero_lt_one)
  back : Tendsto (fun n => (v n).j) atTop atTop → ∀ η : ℝ, 0 < η →
    ∃ᶠ d in atTop, Nonempty (PhysicalSolution h V (x.R (d+1) (earlierInput h x e d))
      (earlierInput h x e d) (x.positive d)) ∧ earlierMark h x e d < J*‖e‖^2+η

theorem earlier_test {p : LowIndex v z} (a : CubeRays F p e)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) {η : ℝ} (d : ℕ) (hs : x.scale d < η)
    (he : PhysicalSolution h V (x.R (d+1) (earlierInput h x e d))
      (earlierInput h x e d) (x.positive d)) (hh : earlierMark h x e d < J*‖e‖^2+η) :
    Nonempty (EarlierTest (potential h V) (unitary h e) (δ := 10*q.setup.δ) p η J) := by
  let f := earlierInput h x e d
  have ht := x.ratio hj d
  have hb : ∀ᶠ n in atTop,
      ‖((x.track n).past d).stage.response (v n).time ((windows v z n).view.adjoint f)‖^2 <
        J*‖e‖^2+η :=
    ((x.limits (d+1)).marked f).eventually (gt_mem_nhds hh)
  have he' : unitary h f = rareEuclideanCorrection (x.positive d) (unitary h e) :=
    unit_correction h _ e
  refine ⟨⟨x.scale d,x.positive d,fun n => (x.track n).past d,
    ht.eventually (ge_mem_nhds hs),fun n => (windows v z n).view.adjoint f,
    unitary h (x.R (d+1) f),?_,?_,?_,?_,?_⟩⟩
  · rw [← he']
    exact he.pull h
  · rw [← he',LinearIsometryEquiv.inner_map_map]
    exact a.pair f
  · simp only [ContinuousLinearMap.sub_apply,inner_sub_right,revert_pair]
    have hk := a.kernel h (fun n => ((x.track n).past d).stage.pos) (x.positive d) ht
    simpa only [ContinuousLinearMap.sub_apply,inner_sub_right,correction] using hk
  · rw [← he',LinearIsometryEquiv.inner_map_map]
    exact (x.limits (d+1)).pair f
  · rw [LinearIsometryEquiv.norm_map]
    exact (hb.mono fun _ hv => hv.le).frequently

end Critical.Modes.Anisotropic
