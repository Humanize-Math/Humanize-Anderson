import PaperAlignment.KineticLocal
import Critical.AlarmByMasks

/-! Resolve the earlier marks in the limiting metric of the original realization. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Seed Shield.Alarm.Series
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance movingStatesBaseUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100



variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {e V : EuclideanRealL2} {J : ℝ}

variable {F : KineticMatrix} (h : F.det ≠ 0) (x : Series v z)

def pastLift (e : EuclideanRealL2) (p : ℕ × ℕ) :=
  (((x.track p.2).u (p.1+1) (earlierInput h x e p.1)):UnitTorusL2)

theorem input_limit (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (hg : CubeMatrices F v) (k : RareWeakPDETest) :
    Tendsto (fun p => x.pastFree k.asLp p - pastLift h x k.asLp p) rareIteratedLimit (𝓝 0) := by
  obtain ⟨G,hG,hn,ha⟩ := hg
  refine tendsto_rareIteratedLimit_of_fixed_limits (b := fun _ => 0) ?_ tendsto_const_nhds
  intro j
  let y n := (x.track n).level (j+1)
  let t n := (v n).time
  let f n := (windows v z n).view.adjoint k.asLp
  let g n := (windows v z n).view.adjoint (earlierInput h x k.asLp j)
  let z' n := Screen.corr (v n).p.a (y n).s (f n)
  have he : Tendsto (fun n => t n • z' n - g n) atTop (𝓝 0) :=
    by
    have hh := Transfer.scaled_strong h (windows v z) hp hG hn (fun n => (y n).stage.pos)
      (x.positive j) (x.ratio hj j) k.asLp
    have ha' (n) : (windows v z n).a = matrixHeat (G n) (hG n) := ha n
    simp_rw [← ha'] at hh
    exact hh
  let D := 10*q.setup.δ
  have hd : 0 < D := mul_pos (by norm_num) q.setup.pos
  have ht : Tendsto (fun n => D⁻¹*‖t n • z' n-g n‖) atTop (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using he.norm.const_mul D⁻¹
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  have h₀ : 0 < t n := (v n).p.r.pos _
  have hb : (y n).s ≤ t n := (x.track n).prior _
  change ‖(y n).stage.R (z' n) - (y n).stage.R ((t n)⁻¹ • g n)‖ ≤ _
  rw [← map_sub,show z' n - (t n)⁻¹ • g n = (t n)⁻¹ • (t n • z' n - g n) by
    rw [smul_sub,inv_smul_smul₀ h₀.ne']]
  refine ((y n).stage.R.le_opNorm _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h₀.le),← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_right (((y n).stage.inverse_bound hd).trans
    (div_le_div_of_nonneg_right hb hd.le)) (inv_nonneg.mpr h₀.le)).trans_eq ?_
  field_simp
  exact mul_comm _ _

theorem state_limit (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (hg : CubeMatrices F v) {α : ℝ} (ha : 0 ≤ α) (k : RareWeakPDETest) :
    Tendsto (fun p => x.perturbed ha k.asLp p - pastLift h x k.asLp p)
      rareIteratedLimit (𝓝 0) := by
  let D := 10*q.setup.δ
  let a := x.testing hp hj 1 ha
  have hd : 0 < D := mul_pos (by norm_num) q.setup.pos
  have ht : Tendsto (fun p => (2+α)/D *
      (a.τ p/(windows v z p.2).t * TestingScale.energy k)) rareIteratedLimit (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      (a.small.mul_const (TestingScale.energy k)).const_mul ((2+α)/D)
  suffices hh : Tendsto (fun p => x.perturbed ha k.asLp p - x.pastFree k.asLp p)
      rareIteratedLimit (𝓝 0) by
    simpa only [sub_add_sub_cancel,zero_add] using hh.add (input_limit h x hj hp hg k)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ((iterated_second.eventually (a.ready k)).mono fun p h => ?_) ht
  obtain ⟨u,hu,_,_,hb⟩ := h
  let y := (x.track p.2).medium (p.1+1)
  obtain ⟨G,hG,hk,_⟩ := (hr p.2).reference ((v p.2).j-(p.1+1))
  have hi := y.intensity hG (hk.trans (matrixKinetic_eq_heat hG)) hd ha u
  rw [hu] at hi
  unfold Series.perturbed Series.pastFree
  dsimp only
  rw [← Track.inverse_medium]
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have he : a.τ p = ((x.track p.2).level (p.1+1)).s := by
    change ((x.track p.2).level (1+p.1)).s = _
    rw [add_comm]
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb
    (div_nonneg y.step.pos.le (windows v z p.2).pos.le))
  have hh := (windows v z p.2).pos
  rw [← mul_assoc,div_mul_cancel₀ _ hh.ne']

end Critical.Modes.Anisotropic
