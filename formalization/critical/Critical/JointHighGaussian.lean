import Critical.JointHighLaplace

/-! Initial branch of the high-threshold projection. Moving the centre
preserves the full joint law, so the Gaussian formula applies to every
rational direction at once. -/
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
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}

def budget (r : Contact.Rates) := max ((2*Real.pi)^2) (r.L*(2*Real.pi)^2/2)

theorem budget_nonneg (r : Contact.Rates) : 0 ≤ budget r :=
  (sq_nonneg _).trans (le_max_left _ _)

theorem large_period (h : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop) :
    Tendsto (fun n => 1/Real.exp (v n).x) atTop atTop := by
  obtain ⟨z,_⟩ := (show ∀ᵐ _ ∂(supply P), True from .of_forall fun _ => trivial).exists
  simpa only [one_div,length_eq] using period h hN (fun _ => z)

def rawAt (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (b : Look Ω m) (ψ : C(UnitTorus,ℝ)) (z : Space Ω) :=
  Alarm.rawTest (coupling b.a.i.strength b.a.i.ε) ψ
    (Record.Point.translateField (-b.u) (Resampling.field φ (Seed.copy W 0) b.a.i z))

theorem raw_moved (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (b : Look Ω m) (ψ : ℕ → C(UnitTorus,ℝ)) :
    IdentDistrib (fun z j => Alarm.raw φ (Seed.copy W 0) b.a.i (ψ j) z)
      (fun z j => rawAt W φ b (ψ j) z) (supply P) (supply P) := by
  let i := b.a.i
  let x := -b.u
  let Φ := Resampling.field φ (Seed.copy W 0) i
  let μ := supply P
  have hm : Measurable Φ := Resampling.field_measurable _ _ _
  have hp : MeasurePreserving (Record.Point.translateField x) (μ.map Φ) (μ.map Φ) := by
    have hl : μ.map Φ = (Seed.product P : Measure (ℕ → Ω)).map
        (φ.sample (Seed.copy W 0) i.ε) := Resampling.field_law _ _ _
    rw [hl]
    exact φ.measurePreserving_sample_translate (Seed.copy W 0) i.positive x
  have hh : IdentDistrib Φ (Record.Point.translateField x ∘ Φ) μ μ :=
    ⟨hm.aemeasurable,(hp.measurable.comp hm).aemeasurable,
      (MeasurePreserving.comp hp (show MeasurePreserving Φ μ (μ.map Φ) from ⟨hm,rfl⟩)).map_eq.symm⟩
  let T (u : FieldSample) (j : ℕ) := Alarm.rawTest (coupling i.strength i.ε) (ψ j) u
  exact hh.comp (u := T) (measurable_pi_lambda _ fun _ => rawTest_measurable _ _)

def rawFamily (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (v : ℕ → Look Ω m) (f g : ℕ → Endpoint) (n : ℕ)
    (z : Space Ω) (j : ℕ) :=
  rawAt W φ (v n) (Endpoint.diagonal f g (fun i => Real.exp_pos (v i).x) n j) z

theorem raw_laplace (h : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop) (f g : ℕ → Endpoint) :
    Laplace (supply P) (fun n => (v n).N) (budget rates)
      (fun j => Endpoint.target (f j) (g j)) (rawFamily W φ v f g) := by
  let ψ := Endpoint.diagonal f g (fun n => Real.exp_pos (v n).x)
  let i (n : ℕ) := (v n).a.i
  apply Laplace.transfer (X := fun n z j => Alarm.raw φ (Seed.copy W 0) (i n) (ψ n j) z)
    _ (fun n => raw_moved W φ (v n) (ψ n))
  constructor
  · intro s r n θ
    exact (raw_combination φ (Seed.copy W 0) (i n) (fun j : s => (r j : ℝ))
      (fun j => ψ n j) θ).1
  intro s r θ η hη
  let D := ‖∑ j : s, (r j : ℝ) • Endpoint.target (f j) (g j)‖^2
  have hc := (Endpoint.norm_limit f g (fun n => Real.exp_pos (v n).x)
    (large_period h hN) s r).const_mul (θ^2/2*budget rates)
  have he : θ^2/2*budget rates*D < θ^2*(budget rates*D)/2 + η := by
    linarith only [hη]
  filter_upwards [hc.eventually (gt_mem_nhds he)] with n hn
  let F := ∑ j : s, (r j : ℝ) • ψ n j
  let X (z : Space Ω) := ∑ j : s, (r j : ℝ)*Alarm.raw φ (Seed.copy W 0) (i n) (ψ n j) z
  obtain ⟨ht,ht'⟩ := raw_combination φ (Seed.copy W 0) (i n) (fun j : s => (r j : ℝ))
    (fun j => ψ n j) θ
  have hz : 0 < mgf X (supply P) (θ*(i n).length) := mgf_pos ht
  have hF := φ.norm_integral_smul_test_le (i n).positive F
  have hS : (i n).strength^2 ≤ budget rates :=
    (pow_le_pow_left₀ (i n).coupling_pos.le (h n).record.strength 2).trans (le_max_left _ _)
  apply (Real.log_le_iff_le_exp hz).mp
  apply (div_le_iff₀ (i n).length_pos).mp
  exact ht'.trans_le ((mul_le_mul (mul_le_mul_of_nonneg_left hS (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) hF 2) (sq_nonneg _)
      (mul_nonneg (by positivity) (budget_nonneg rates))).trans hn.le)

end PointCut.Look
end Critical.Shield.Method
