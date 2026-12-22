import PaperAlignment.FormMarked
import Critical.AlarmTestingSamples

/-! The J observable, including the observation itself. Any fixed
positive heat time works, by comparison to the unsmoothed inverse
on a fixed input along the iterated limit. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 1800000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

namespace Series
variable {x : Series v z} {α J : ℝ} {a : TestingScale (windows v z)}

set_option maxRecDepth 3500

def response (x : Series v z) (ha : 0 < α) (f : EuclideanRealL2) (j n : ℕ) :=
  let b := (x.track n).medium j
  b.state (terminalSmoothing α ((x.track n).level j).s ha.le b.step.pos
    ((windows v z n).view.adjoint f))

theorem response_eq (b : x.Aligned 0 a) (f : EuclideanRealL2) (j n : ℕ) :
    x.response b.pos f j n = x.distorted 0 a false (j,n) f := by
  rw [b.apply]
  exact congrArg (fun i => x.response b.pos f i n) (Nat.zero_add j).symm

theorem response_sq (x : Series v z) (ha : 0 < α) (f : EuclideanRealL2) (j n : ℕ) :
    ‖x.response ha f j n‖^2 = (v n).markedAt j ha f (z n) := by
  let y := x.track n
  unfold Visit.markedAt
  rw [y.heatAt j ha,(v n).inverseAt_eq j (y.stamp j) (y.medium j).step]
  rfl

theorem select_full_marks (x : Series v z)
    (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop) (ha : 0 < α) :
    ∃ (ρ : ℕ → ℕ) (D : ℕ → RealOp), StrictMono ρ ∧ ∀ j f g,
      Tendsto (fun n => ⟪x.response ha f j (ρ n),x.response ha g j (ρ n)⟫_ℝ)
        atTop (𝓝 ⟪f,D j g⟫_ℝ) := by
  classical
  letI : TopologicalSpace.SeparableSpace EuclideanRealL2 :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume : Measure (Coordinates 4))))
  let a := x.testing hp hj 0 ha.le
  let U (j n : ℕ) := x.distorted 0 a false (j,n)
  let V (j n : ℕ) : RealOp := (U j n).adjoint ∘L U j n
  let C := Medium.ceiling a.α (10*q.setup.δ)
  have b : x.Aligned 0 a := ⟨ha,fun _ => rfl⟩
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hc := Medium.ceiling_nonneg b.pos hd
  have hU (j : ℕ) : ∀ᶠ n in atTop, ‖U j n‖ ≤ C := by
    filter_upwards [a.vanishing.eventually (gt_mem_nhds zero_lt_one)] with n hn
    apply ContinuousLinearMap.opNorm_le_bound _ hc
    intro f
    let y := (x.track n).medium (0+j)
    obtain ⟨G,hG,hk,_⟩ := (hr n).reference ((v n).j-(0+j))
    have hs : ((x.track n).level (0+j)).s ≤ 1 := ((x.track n).prior _).trans hn.le
    rw [show U j n = x.distorted 0 a false (j,n) from rfl,b.apply]
    exact (y.test_uniform hG (hk.trans (matrixKinetic_eq_heat hG)) hd b.pos hs _).trans
      (mul_le_mul_of_nonneg_left ((windows v z n).lift_norm f) hc)
  let Y (j n : ℕ) := if ‖U j n‖ ≤ C then V j n else 0
  have hy (j n : ℕ) : ‖Y j n‖ ≤ C^2 := by
    unfold Y
    split
    · rename_i h
      refine ((U j n).adjoint.opNorm_comp_le (U j n)).trans ?_
      rw [ContinuousLinearMap.adjoint.norm_map,← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) h _
    · rw [norm_zero]
      exact sq_nonneg _
  obtain ⟨ρ,D,hρ,hh⟩ := exists_weak_operator_family_subsequence_real
    (fun _ => C^2) (fun _ => sq_nonneg _) Y hy
  refine ⟨ρ,D,hρ,fun j f g => ((hh j).2 f g).congr' ?_⟩
  filter_upwards [hρ.tendsto_atTop.eventually (hU j)] with n hn
  unfold Y V
  rw [if_pos hn,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  exact congrArg₂ (fun u v : UnitTorusL2 => ⟪u,v⟫_ℝ) (response_eq b f j (ρ n)).symm (response_eq b g j (ρ n)).symm

end Series
end Critical.Shield.Alarm