import Critical.JointHighRecover
import Critical.AlarmMaskOperators

/-! All compactly supported tests and all fixed delays are handled
by a single weak compactness argument. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


set_option maxRecDepth 3500
open scoped ENNReal
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

namespace Journey
variable (a : Journey v W φ L B J rates e K)
    (ω : ℕ → Space Ω) {h : EuclideanRealL2}

def observed (j n : ℕ) : RealOp :=
  let w := (v n).window (ω n)
  let r := a.medium ω (j,n)
  let S := (a.testing ω).S (j,n)
  w.view ∘L (w.t • ((S*r.effective*S).restrictScalars ℝ)) ∘L w.view.adjoint

theorem observed_eq (k : RareWeakPDETest) (j n : ℕ) :
    a.observed ω j n k.asLp = a.seen ω k (j,n) := rfl

theorem observed_sub {ρ : ℕ → ℕ} (ht : StrictMono ρ) (j n : ℕ) :
    (a.sub ht).observed (ω ∘ ρ) j n = a.observed ω j (ρ n) := rfl

theorem observed_bound (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ‖a.observed ω j n‖ ≤ B := by
  let D := 10*q.setup.δ
  let α : ℝ := 1/8
  let C := (Medium.ceiling α D+1)*(2*(1+α⁻¹)+1)
  have hd : 0 < D := mul_pos (by norm_num) q.setup.pos
  have ha : 0 < α := by unfold α; norm_num
  have hD := Medium.ceiling_nonneg ha hd
  have hC : 0 ≤ C := by unfold C; positivity
  have hs := a.depth_pos j
  let B := C/(a.depth j/2)
  have hB : 0 ≤ B := div_nonneg hC (half_pos hs).le
  refine ⟨B,hB,?_⟩
  filter_upwards [(a.ratio j).eventually (lt_mem_nhds (half_lt_self hs))] with n hn
  let w := (v n).window (ω n)
  let r := a.medium ω (j,n)
  let S := (a.testing ω).S (j,n)
  obtain ⟨G,hG,hk,_⟩ := (a.valid n).record.origin.reference ((v n).prev j)
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro f
  let u := w.view.adjoint f
  have hh := r.tested_norm hG (hk.trans (matrixKinetic_eq_heat hG)) hd ha (a.prior n j) u
  change ‖w.view (w.t • S (r.effective (S u)))‖ ≤ B*‖f‖
  refine (@chart_le w.z w.L ⟨w.lpos⟩ _).trans ?_
  unfold B
  rw [div_mul_eq_mul_div,le_div_iff₀ (half_pos hs),norm_smul,
    Real.norm_of_nonneg w.pos.le,mul_right_comm,mul_comm w.t]
  exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ w.pos).mp hn.le)
    (norm_nonneg _)).trans (hh.trans (mul_le_mul_of_nonneg_left (w.lift_norm f) hC))

theorem observe :
    ∃ (ρ : ℕ → ℕ) (T : ℕ → RealOp), StrictMono ρ ∧ ∀ j f g,
      Tendsto (fun n => ⟪a.observed ω j (ρ n) f,g⟫_ℝ) atTop (𝓝 ⟪T j f,g⟫_ℝ) := by
  classical
  letI : TopologicalSpace.SeparableSpace EuclideanRealL2 :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (Lp ℝ 2 (volume : Measure (Coordinates 4))))
  choose B hb he using a.observed_bound ω
  let Y (j n : ℕ) := if ‖a.observed ω j n‖ ≤ B j then a.observed ω j n else 0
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



def Envelope (h : EuclideanRealL2) : Prop :=
  ∀ k : RareWeakPDETest, ∃ (A : ℝ) (p : ℕ), 0 ≤ A ∧ ∀ (i : ℕ) (g : Coordinates 4 → ℝ)
    (hg : Continuous g) (hc : HasCompactSupport g) (N : ℝ), 0 ≤ N →
    (∀ y, rareProfileWeight y * ‖g y‖ ≤ N) →
    ∀ ε > 0, ∀ᶠ n in atTop,
    ‖⟪a.observed ω i n k.asLp,rareContinuousCompactLp g hg hc⟫_ℝ -
        (∫ y, h y * rareScaledHeatFn (1/8*a.depth i) k.value y *
           rareEuclideanHeatAtTime (1/8*a.depth i) (rareContinuousCompactLp g hg hc) y)‖ ≤
        A*((i:ℝ)+1)^p * a.depth i*N+ε

private theorem envelope_le {F : ℕ → ℝ} {a b : ℝ}
    (ht : Tendsto F atTop (𝓝 a)) (hb : ∀ ε > 0, ∀ᶠ n in atTop, F n ≤ b+ε) : a ≤ b := by
  by_contra! h
  have hh := le_of_tendsto ht (hb _ (half_pos (sub_pos.mpr h)))
  linarith

theorem identify (hf : a.Envelope ω h) :
    ∃ (ρ : ℕ → ℕ) (hρ : StrictMono ρ), (a.sub hρ).Fields (ω ∘ ρ) h := by
  obtain ⟨ρ,T,hρ,hT⟩ := a.observe ω
  refine ⟨ρ,hρ,fun k => ⟨fun j => T j k.asLp,?_,?_⟩⟩
  · intro j g
    simp only [← observed_eq,observed_sub]
    exact hT j k.asLp g
  obtain ⟨A,p,hA,hk⟩ := hf k
  refine ⟨A,p,hA,?_⟩
  intro j g hg hc N hN hgate
  rw [radii_square]
  apply envelope_le ((hT j k.asLp (rareContinuousCompactLp g hg hc)).sub_const _).norm
  exact fun ε hε => hρ.tendsto_atTop.eventually (hk j g hg hc N hN hgate ε hε)

end Journey
end PointCut.Look
end Critical.Shield.Method
