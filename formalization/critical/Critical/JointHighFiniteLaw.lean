import Critical.JointHighFinite

/-! Initial-layer Gaussian probes and the clipping exceptional set at
a fixed price. The list consists of smooth compact products. -/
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

variable {d : ℕ}

theorem compact_laplace (hv : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (a : Direct.List) :
    Laplace (supply P) (fun n => (v n).N) (budget rates)
      a.test (compactFamily W φ v a) := by
  obtain ⟨z,_⟩ := (show ∀ᵐ _ ∂(supply P), True from .of_forall fun _ => trivial).exists
  let w n := (v n).window z
  let ψ := a.ψ w
  let i n := (v n).a.i
  constructor
  · intro s r n θ
    exact (raw_combination φ (Seed.copy W 0) (i n) (fun j : s => (r j : ℝ))
      (fun j => ψ n j) θ).1
  intro s r θ η hη
  have hp := period hv hN (fun _ => z)
  filter_upwards [a.size hp s r] with n hn
  let F := ∑ j : s, (r j : ℝ) • ψ n j
  let X (z : Space Ω) := ∑ j : s, (r j : ℝ)*Alarm.raw φ (Seed.copy W 0) (i n) (ψ n j) z
  obtain ⟨ht,ht'⟩ := raw_combination φ (Seed.copy W 0) (i n) (fun j : s => (r j : ℝ))
    (fun j => ψ n j) θ
  have hz : 0 < mgf X (supply P) (θ*(i n).length) := mgf_pos ht
  have hF := (φ.norm_integral_smul_test_le (i n).positive F).trans hn
  have hS : (i n).strength^2 ≤ budget rates :=
    (pow_le_pow_left₀ (i n).coupling_pos.le (hv n).record.strength 2).trans (le_max_left _ _)
  apply (Real.log_le_iff_le_exp hz).mp
  apply (div_le_iff₀ (i n).length_pos).mp
  have hh := ht'.trans_le (mul_le_mul (mul_le_mul_of_nonneg_left hS (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) hF 2) (sq_nonneg _)
      (mul_nonneg (by positivity) (budget_nonneg rates)))
  exact hh.trans (by linarith only [hη])

theorem clipped (h : b.Valid W φ L B J rates e K) :
    supply P (changed φ (Seed.copy W 0) B b.a.i) ≤ ENNReal.ofReal (Real.exp (-3*b.N)) := by
  have hh := h.record.origin.start
  rw [← ofReal_measureReal (μ := supply P) (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  refine hh.price.trans (Real.exp_le_exp.mpr ?_)
  change -180*b.a.N ≤ -3*b.a.i.length
  linarith only [hh.high,b.a.i.length_pos]

theorem finite_law (hv : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hj : ∀ n, (v n).j ≤ d) {p : ℝ} (hp : p < 3) :
    ∃ s : Point.High.Tests (supply P) (fun n => (v n).N) (budget rates) p,
      ∀ θ ω h, Point.High.Selected s θ ω h →
        ∀ R, Limits (v ∘ θ) ω R → Frozen (v ∘ θ) ω h R := by
  obtain ⟨a⟩ := Direct.exists_list
  let F (_ n : ℕ) := changed φ (Seed.copy W 0) B (v n).a.i
  let s := (compact_laplace hv hN a).tests p F
    (fun _ => ⟨3,hp,.of_forall fun n => clipped (hv n)⟩)
  refine ⟨s,?_⟩
  intro θ ω h hθ R hl
  exact hl.initial_frozen (fun n => hv (θ n)) (hN.comp hθ.mono.tendsto_atTop)
    (fun n => hj (θ n)) a (hθ.avoid 0) hθ.limit

end PointCut.Look
end Critical.Shield.Method
