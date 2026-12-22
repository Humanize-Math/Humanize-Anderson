import PaperAlignment.CommonCover

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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

theorem Falls.limit {Y : ℕ → Contact (Space Ω) β}
    (h : ∀ i, Falls (supply P) (paperHeatEntry (Y i) hσ hu) w C c)
    (hb : ∀ i, Bounded (Y i) hσ hu D)
    (he : ∀ᵐ z ∂supply P, ∀ p : Pair,
      Tendsto (fun n => paperHeatEntry (Y n) hσ hu z p) atTop
        (𝓝 (paperHeatEntry y hσ hu z p))) :
    Falls (supply P) (paperHeatEntry y hσ hu) w C c := by
  intro p
  let F n z := conj (paperHeatEntry (Y n) hσ hu z p.1)
  let H n z := paperHeatEntry (Y n) hσ hu z p.2
  have hm n : Measurable (F n) :=
    Complex.continuous_conj.measurable.comp (smear_measurable _ _ _ _)
  have hn n : Measurable (H n) := smear_measurable _ _ _ _
  have hf n z : ‖F n z‖ ≤ D := by unfold F; rw [Complex.norm_conj];exact hb _ _ _
  have hg n z : ‖H n z‖ ≤ D := hb _ _ _
  have h₁ : ∀ᵐ z ∂supply P, Tendsto (fun n => F n z) atTop
      (𝓝 (conj (paperHeatEntry y hσ hu z p.1))) :=
    he.mono (fun _ hz => Complex.continuous_conj.continuousAt.tendsto.comp (hz p.1))
  have h₂ : ∀ᵐ z ∂supply P, Tendsto (fun n => H n z) atTop
      (𝓝 (paperHeatEntry y hσ hu z p.2)) := he.mono (fun _ hz => hz p.2)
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

theorem entry_limit (hσ : 0 < σ) (hu : σ ≤ 1)
    {Y : ℕ → Contact (Space Ω) β} {w : Space Ω}
    (ha : ∀ n, (Y n).a = y.a) (ht : ∀ n, (Y n).s = y.s)
    (hG : Tendsto (fun n => (Y n).G w) atTop (𝓝 (y.G w))) (p : Pair) :
    Tendsto (fun n => paperHeatEntry (Y n) hσ hu w p) atTop
      (𝓝 (paperHeatEntry y hσ hu w p)) := by
  let F := MatrixSmoothing.leg y.a hσ hu y.positive
  let V (T : UnitTorusOperator) :=
    ((y.S^3:ℝ):ℂ)*⟪F p.1,(T - y.a.shortGreen y.s) (F p.2)⟫_ℂ
  have hc : Continuous V := by unfold V; fun_prop
  have hh (n : ℕ) (x : UnitTorus) : MatrixSmoothing.leg (Y n).a hσ hu (Y n).positive x = F x := by
    have h' (s v : ℝ) (hs : 0 < s) (hv : 0 < v) (he : s = v) :
        MatrixSmoothing.leg (Y n).a hσ hu hs x = MatrixSmoothing.leg y.a hσ hu hv x := by
      subst v;rw [ha n]
    exact h' _ _ _ _ (by rw [Contact.S,Contact.S,ht])
  have he (n : ℕ) : paperHeatEntry (Y n) hσ hu w p = V ((Y n).G w) := by
    rw [paperHeatEntry,legEntry_eq,hh,hh,ha,ht,Contact.S,ht]
    rfl
  simp_rw [he]
  rw [← reconstructed_eq]
  exact hc.continuousAt.tendsto.comp hG

end Comparison
end Critical.Shield.Reset
