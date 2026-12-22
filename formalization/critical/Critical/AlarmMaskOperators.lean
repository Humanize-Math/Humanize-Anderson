import Critical.AlarmMaskVector
import Critical.AlarmMaskRelative

/-! Simultaneous weak compactness of the observed effective potentials.
The compactness argument is independent of the selected weak limit
of the solution itself. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxRecDepth 3500
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Series
variable (x : Series v z)

def observed {α : ℝ} (ha : 0 < α) (j n : ℕ) : RealOp :=
  let w := windows v z n
  let r := (x.track n).medium j
  let S := terminalSmoothing α ((x.track n).level j).s ha.le r.step.pos
  w.view ∘L (w.t • ((S*r.effective*S).restrictScalars ℝ)) ∘L w.view.adjoint

theorem observed_eq {α : ℝ} (ha : 0 < α)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (d j n : ℕ) (k : RareWeakPDETest) :
    x.observed ha (d+j) n k.asLp = x.seen d (x.testing hp hj d ha.le) k (j,n) := rfl

theorem observed_sub {α : ℝ} (ha : 0 < α) {ρ : ℕ → ℕ} (ht : StrictMono ρ) (j n : ℕ) :
    (x.sub ht).observed ha j n = x.observed ha j (ρ n) := rfl

theorem observed_bound (hr : ∀ n, (v n).p.Origin W φ L B)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) {α : ℝ} (ha : 0 < α) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ‖x.observed ha j n‖ ≤ B := by
  let a := x.testing hp hj 0 ha.le
  let D := 10*q.setup.δ
  let C := (Medium.ceiling α D+1)*(2*(1+α⁻¹)+1)
  have hd : 0 < D := mul_pos (by norm_num) q.setup.pos
  have hD := Medium.ceiling_nonneg ha hd
  have hC : 0 ≤ C := by unfold C; positivity
  have hs := x.depth_pos j
  let B := C/(x.depth j/2)
  have hB : 0 ≤ B := div_nonneg hC (half_pos hs).le
  refine ⟨B,hB,?_⟩
  filter_upwards [(x.depth_limit hj j).eventually (lt_mem_nhds (half_lt_self hs)),
    a.vanishing.eventually (gt_mem_nhds zero_lt_one)] with n hn hm
  let w := windows v z n
  let r := (x.track n).medium j
  let S := terminalSmoothing α ((x.track n).level j).s ha.le r.step.pos
  obtain ⟨G,hG,hk,_⟩ := (hr n).reference ((v n).j-j)
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro f
  let u := w.view.adjoint f
  have hh := r.tested_norm hG (hk.trans (matrixKinetic_eq_heat hG)) hd ha
    (((x.track n).prior j).trans hm.le) u
  change ‖w.view (w.t • S (r.effective (S u)))‖ ≤ B*‖f‖
  refine (@chart_le w.z w.L ⟨w.lpos⟩ _).trans ?_
  unfold B
  rw [div_mul_eq_mul_div,le_div_iff₀ (half_pos hs),norm_smul,
    Real.norm_of_nonneg w.pos.le,mul_right_comm,mul_comm w.t]
  exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ w.pos).mp hn.le)
    (norm_nonneg _)).trans (hh.trans (mul_le_mul_of_nonneg_left (w.lift_norm f) hC))

theorem observe (hr : ∀ n, (v n).p.Origin W φ L B)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) {α : ℝ} (ha : 0 < α) :
    ∃ (ρ : ℕ → ℕ) (T : ℕ → RealOp), StrictMono ρ ∧ ∀ j f g,
      Tendsto (fun n => ⟪x.observed ha j (ρ n) f,g⟫_ℝ) atTop (𝓝 ⟪T j f,g⟫_ℝ) := by
  classical
  letI : TopologicalSpace.SeparableSpace EuclideanRealL2 :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume : Measure (Coordinates 4))))
  choose B hb he using x.observed_bound hr hp hj ha
  let Y (j n : ℕ) := if ‖x.observed ha j n‖ ≤ B j then x.observed ha j n else 0
  have hy (j n) : ‖Y j n‖ ≤ B j := by
    unfold Y
    split
    · assumption
    · rw [norm_zero]
      exact hb j
  obtain ⟨ρ,T,hρ,hh⟩ := exists_weak_operator_family_subsequence_real B hb Y hy
  refine ⟨ρ,T,hρ,fun j f g => ?_⟩
  rw [real_inner_comm g (T j f)]
  refine ((hh j).2 g f).congr' ?_
  filter_upwards [hρ.tendsto_atTop.eventually (he j)] with n hn
  unfold Y
  rw [if_pos hn,real_inner_comm]

end Series
end Critical.Shield.Alarm

