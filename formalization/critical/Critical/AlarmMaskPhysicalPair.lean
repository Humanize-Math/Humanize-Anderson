import Critical.AlarmMaskVector
import Critical.AlarmMaskRelative

/-! The two large-scale limits needed for the weak equation follow
from the same sequence of tested vectors, one at each delay from
the observation. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Series
variable {x : Series v z} {a : TestingScale (windows v z)}
    {k : RareWeakPDETest} {w : ℕ → EuclideanRealL2}

def WeakField (x : Series v z) (d : ℕ) (a : TestingScale (windows v z))
    (k : RareWeakPDETest) (w : ℕ → EuclideanRealL2) : Prop :=
  ∀ j g, Tendsto (fun n => ⟪x.seen d a k (j,n),g⟫_ℝ) atTop (𝓝 ⟪w j,g⟫_ℝ)

theorem seen_inner (x : Series v z) (d : ℕ) (a : TestingScale (windows v z))
    (k : RareWeakPDETest) (p : ℕ × ℕ) (g : EuclideanRealL2) :
    ⟪x.seen d a k p,g⟫_ℝ = ⟪x.vector d a k p,(windows v z p.2).view.adjoint g⟫_ℝ :=
  (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

theorem scaled_eq (x : Series v z) (d : ℕ) (a : TestingScale (windows v z))
    (k g : RareWeakPDETest) (p : ℕ × ℕ) :
    x.scaled d a k g p = a.τ p/(v p.2).time * ⟪x.seen d a k p,g.asLp⟫_ℝ := by
  have ht : 0 < (v p.2).time := (windows v z p.2).pos
  rw [seen_inner,vector,real_inner_smul_left,← mul_assoc,div_mul_cancel₀ _ ht.ne',
    real_pair,TestingScale.S,terminalSmoothing_inner_symmetric,Medium.symm_eff]
  rfl

theorem weak_vanishes
    (hw : ∀ k, ∃ w, x.WeakField d a k w ∧ Smears k h w (x.radii d) a.α) :
    x.Vanishes d a := by
  intro k g
  obtain ⟨w,hh,hk⟩ := hw k
  have he := hk.fixed (x.radii_pos d) (inv_nonneg.mpr (shrink_pos q).le)
    (shrink_pos q) (shrink_lt q) (x.radii_small d) g
  have h₀ : Tendsto (fun p => ⟪x.seen d a k p,g.asLp⟫_ℝ) rareIteratedLimit
      (𝓝 (∫ y, h y*k.value y*g.asLp y)) :=
    tendsto_rareIteratedLimit_of_fixed_limits (b := fun j => ⟪w j,g.asLp⟫_ℝ)
      (fun j => hh j g.asLp) he
  have ht := a.small.mul h₀
  rw [zero_mul] at ht
  exact ht.congr' (.of_forall fun p => (x.scaled_eq d a k g p).symm)

namespace Aligned

variable (b : x.Aligned d a) (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (hg : Matrices v)

include b in
theorem bulk_eq {G : KineticMatrix} {hG : matrixCube G (1/8)} (p : ℕ × ℕ)
    (ha : (v p.2).p.a = matrixHeat G hG) (hα : a.α ≤ 1/4) (f : EuclideanRealL2)
    (k : RareWeakPDETest) :
    let hs := ((x.track p.2).level (d+p.1)).stage.pos
    x.bulk d f a false k p = ⟪x.vector d a k p,
      Compensate.op hG hs hα ((x.track p.2).u d f)⟫_ℝ := by
  intro hs
  rw [vector,real_inner_smul_left,real_pair,TestingScale.S,terminalSmoothing_inner_symmetric,
    Medium.symm_eff]
  let T := Compensate.op hG hs hα ((x.track p.2).u d f)
  have he : terminalSmoothing a.α (a.τ p) a.nonnegative (a.positive p) T =
      Mass.heat (v p.2).p.a ((x.track p.2).level (d+p.1)).s ((x.track p.2).u d f) := by
    rw [ha,Compensate.factor hG hs hα b.pos.le]
    exact congrArg (fun A : UnitTorusOperator => A T) (b.heat p)
  unfold T at he
  rw [he]
  rfl

include b hr hj hg in
theorem bulk_fixed (hα : a.α ≤ 1/4) (f : EuclideanRealL2) (hw : x.WeakField d a k w)
    (j : ℕ) :
    Tendsto (fun n => x.bulk d f a false k (j,n)) atTop
      (𝓝 ⟪w j,rareEuclideanHeatAtTime ((1-a.α)*(x.radii d j)^2) (x.R d f)⟫_ℝ) := by
  obtain ⟨G,hG,hn,ha⟩ := hg
  rw [radii_square]
  let g := rareEuclideanHeatAtTime ((1-a.α)*x.depth (d+j)) (x.R d f)
  have ht := x.depth_limit hj (d+j)
  obtain ⟨C,hC,hb⟩ := b.vector_bound hr k (x.depth_pos _) ht
  have hs (n : ℕ) := ((x.track n).level (d+j)).stage.pos
  have hu := x.compensated hr a hG hn hα d f hs (x.depth_pos _) ht
  have hy := hu.norm.const_mul C
  rw [norm_zero,mul_zero] at hy
  refine (hw j g).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hb.mono fun n h => ?_) hy)
  rw [dist_comm,dist_eq_norm,b.bulk_eq _ (ha n) hα,seen_inner,← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

end Aligned
end Series
end Critical.Shield.Alarm

