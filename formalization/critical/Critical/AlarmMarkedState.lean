import Critical.AlarmKernelStrong
import Critical.AlarmIntensity

/-! Compact tests recover the marked norm: the exact earlier
resolvent applied to the physical correction and the response to the
smoothed probe differ by a vanishing amount in observation units. -/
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
variable (x : Series v z)

def pastLift (e : EuclideanRealL2) (p : ℕ × ℕ) :=
  (((x.track p.2).u (p.1+1) (x.earlier_input e p.1)):UnitTorusL2)

def pastFree (e : EuclideanRealL2) (p : ℕ × ℕ) :=
  let y := (x.track p.2).level (p.1+1)
  y.stage.R (Screen.corr (v p.2).p.a y.s ((windows v z p.2).view.adjoint e))

def perturbed {α : ℝ} (ha : 0 ≤ α) (e : EuclideanRealL2) (p : ℕ × ℕ) :=
  let a := (x.track p.2).medium (p.1+1)
  a.state (terminalSmoothing α ((x.track p.2).level (p.1+1)).s ha a.step.pos
    ((windows v z p.2).view.adjoint e))

theorem input_limit (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (hg : Matrices v) (k : RareWeakPDETest) :
    Tendsto (fun p => x.pastFree k.asLp p - x.pastLift k.asLp p) rareIteratedLimit (𝓝 0) := by
  obtain ⟨G,hG,hn,ha⟩ := hg
  refine tendsto_rareIteratedLimit_of_fixed_limits (b := fun _ => 0) ?_ tendsto_const_nhds
  intro j
  let y n := (x.track n).level (j+1)
  let t n := (v n).time
  let f n := (windows v z n).view.adjoint k.asLp
  let g n := (windows v z n).view.adjoint (x.earlier_input k.asLp j)
  let z' n := Screen.corr (v n).p.a (y n).s (f n)
  have he : Tendsto (fun n => t n • z' n - g n) atTop (𝓝 0) :=
    Window.scaled_strong hp hG hn ha (fun n => (y n).stage.pos)
      (x.positive j) (x.ratio hj j) k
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
    (hg : Matrices v) {α : ℝ} (ha : 0 ≤ α) (k : RareWeakPDETest) :
    Tendsto (fun p => x.perturbed ha k.asLp p - x.pastLift k.asLp p)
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
    simpa only [sub_add_sub_cancel,zero_add] using hh.add (x.input_limit hj hp hg k)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ((iterated_second.eventually (a.ready k)).mono fun p h => ?_) ht
  obtain ⟨u,hu,_,_,hb⟩ := h
  let y := (x.track p.2).medium (p.1+1)
  obtain ⟨G,hG,hk,_⟩ := (hr p.2).reference ((v p.2).j-(p.1+1))
  have hi := y.intensity hG (hk.trans (matrixKinetic_eq_heat hG)) hd ha u
  rw [hu] at hi
  unfold perturbed pastFree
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

end Series
end Critical.Shield.Alarm

