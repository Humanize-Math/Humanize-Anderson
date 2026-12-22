import PaperAlignment.CommonAnchorMoments
import PaperAlignment.CommonCovPath

/-! Covariance at a strip endpoint with an arbitrary common measurement matrix. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance faceReferenceLimitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 810000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open Decay Decay.MatrixLine Trajectory.FirstContact.Contact
open Alarm.OffBall.Collar
variable {Ξ : Type} [MeasurableSpace Ξ]

open Stay.Source.EndpointKernel Cluster

local notation "Quad" => (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus)
variable {L c w : ℝ} {K₀ : Tape j → Pair → ℂ}

open ProbabilityTheory

open Topology
variable {hσ : 0 < σ} {hu : σ ≤ 1} 

theorem Falls.anchor_limit {Y : ℕ → Contact (Space Ω) β}
    {U : ∀ n, Reference (Y n)} {V : Reference y}
    (h : ∀ i, Falls (supply P) (anchorEntry (U i) hσ hu) w C c)
    (hb : ∀ i z p, ‖anchorEntry (U i) hσ hu z p‖ ≤ D)
    (he : ∀ᵐ z ∂supply P, ∀ p : Pair,
      Tendsto (fun n => anchorEntry (U n) hσ hu z p) atTop
        (𝓝 (anchorEntry V hσ hu z p))) :
    Falls (supply P) (anchorEntry V hσ hu) w C c := by
  intro p
  let F n z := conj (anchorEntry (U n) hσ hu z p.1)
  let H n z := anchorEntry (U n) hσ hu z p.2
  have hm n : Measurable (F n) :=
    Complex.continuous_conj.measurable.comp (anchor_measurable _ _ _ _)
  have hn n : Measurable (H n) := anchor_measurable _ _ _ _
  have hf n z : ‖F n z‖ ≤ D := by unfold F; rw [Complex.norm_conj];exact hb _ _ _
  have hg n z : ‖H n z‖ ≤ D := hb _ _ _
  have h₁ : ∀ᵐ z ∂supply P, Tendsto (fun n => F n z) atTop
      (𝓝 (conj (anchorEntry V hσ hu z p.1))) :=
    he.mono (fun _ hz => Complex.continuous_conj.continuousAt.tendsto.comp (hz p.1))
  have h₂ : ∀ᵐ z ∂supply P, Tendsto (fun n => H n z) atTop
      (𝓝 (anchorEntry V hσ hu z p.2)) := he.mono (fun _ hz => hz p.2)
  have h₃ := tendsto_integral_of_dominated_convergence (fun _ => D)
    (fun n => (hm n).aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall (hf n)) h₁
  have h₄ := tendsto_integral_of_dominated_convergence (fun _ => D)
    (fun n => (hn n).aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall (hg n)) h₂
  have h₅ := tendsto_integral_of_dominated_convergence (fun _ => D*D)
    (fun n => ((hm n).mul (hn n)).aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall fun z => by
      rw [norm_mul]
      exact mul_le_mul (hf _ _) (hg _ _) (norm_nonneg _) ((norm_nonneg _).trans (hf n z)))
    ((h₁.and h₂).mono fun _ hz => hz.1.mul hz.2)
  exact le_of_tendsto (h₅.sub (h₃.mul h₄)).norm (.of_forall fun n => h n p)


theorem moving_entry (V : Reference y)
    (hσ : 0 < σ) (hu : σ ≤ 1) {Y : ℕ → Contact (Space Ω) β} {w : Space Ω}
    (ha : ∀ n, (Y n).a = y.a) (ht : ∀ n, (Y n).s = y.s)
    (h : Tendsto (fun n => (Y n).b.V w) atTop (𝓝 (y.b.V w))) (p : Pair) :
    Tendsto (fun n => anchorEntry (V.move (ha n)) hσ hu w p) atTop
      (𝓝 (anchorEntry V hσ hu w p)) := by
  have hh : Tendsto (fun n => (V.move (ha n)).R w) atTop (𝓝 (V.R w)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hv : Tendsto (fun n => ‖y.b.V w - (Y n).b.V w‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := y.b.V w) |>.sub h).norm
    refine squeeze_zero (fun _ => norm_nonneg _)
      (fun n => ?_) (show Tendsto (fun n => y.S/(β/2) * ‖y.b.V w - (Y n).b.V w‖ *
        ‖V.R w‖) atTop (𝓝 0) by simpa using (hv.const_mul (y.S/(β/2))).mul_const ‖V.R w‖)
    rw [Reference.resolvent (V.move (ha n)) V rfl (ha n) (ht n)]
    have he : (Y n).S = y.S := by rw [Contact.S,Contact.S,ht n]
    have hb := (V.move (ha n)).bound w
    rw [he] at hb
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _))
  let F := MatrixSmoothing.leg V.heat hσ hu y.positive
  let Z (T : UnitTorusOperator) :=
    ((y.S^3:ℝ):ℂ)*⟪F p.1,(T - V.heat.shortGreen y.s) (F p.2)⟫_ℂ
  have hc : Continuous Z := by unfold Z; fun_prop
  have hl (n : ℕ) (u : UnitTorus) :
      MatrixSmoothing.leg (V.move (ha n)).heat hσ hu (Y n).positive u = F u := by
    have h' (s v : ℝ) (hs : 0 < s) (hv : 0 < v) (he : s = v) :
        MatrixSmoothing.leg V.heat hσ hu hs u = MatrixSmoothing.leg V.heat hσ hu hv u := by
      subst v; rfl
    exact h' _ _ _ _ (by rw [Contact.S,Contact.S,ht])
  have he (n : ℕ) : anchorEntry (V.move (ha n)) hσ hu w p = Z ((V.move (ha n)).R w) := by
    rw [anchorEntry,hl,hl,ht,Contact.S,ht]
    rfl
  simp_rw [he]
  exact hc.continuousAt.tendsto.comp hh

end Comparison
end Critical.Shield.Reset
