import Critical.JointHighCheap
import Critical.AlarmProjectionTape

/-! Quadratic Laplace bounds for the countable probe family at a
positive height. A uniform variance budget suffices: for these tails
one does not need the precise running variance at the cutoff. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000


namespace Point.High

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {N : ℕ → ℝ}
  {V v : ℝ} {f : ℕ → EuclideanRealL2} {X Y : ℕ → Z → ℕ → ℝ}

structure Laplace (μ : Measure Z) (N : ℕ → ℝ) (V : ℝ)
    (f : ℕ → EuclideanRealL2) (X : ℕ → Z → ℕ → ℝ) : Prop where
  integrable : ∀ (s : Finset ℕ) (q : s → ℚ) n θ,
    Integrable (fun ω => Real.exp ((θ*N n) * ∑ i : s, (q i : ℝ) * X n ω i)) μ
  quadratic : ∀ (s : Finset ℕ) (q : s → ℚ) (θ η : ℝ), 0 < η → ∀ᶠ n in atTop,
    mgf (fun ω => ∑ i : s, (q i : ℝ) * X n ω i) μ (θ*N n) ≤
      Real.exp ((θ^2*(V*‖∑ i : s, (q i : ℝ) • f i‖^2)/2 + η)*N n)

namespace Laplace

def tests (h : Laplace μ N V f X) (p : ℝ) (bad : ℕ → ℕ → Set Z)
    (hb : ∀ k, ∃ b > p, ∀ᶠ n in atTop, μ (bad k n) ≤ ENNReal.ofReal (Real.exp (-b*N n))) :
    Tests μ N V p := ⟨X,f,h.integrable,h.quadratic,bad,hb⟩

private theorem tilt {A B : Z → ℕ → ℝ} (h : IdentDistrib A B μ μ)
    (s : Finset ℕ) (q : s → ℚ) (r : ℝ) :
    IdentDistrib (fun ω => Real.exp (r*∑ i : s, (q i : ℝ) * A ω i))
      (fun ω => Real.exp (r*∑ i : s, (q i : ℝ) * B ω i)) μ μ := by
  let T (u : ℕ → ℝ) := Real.exp (r*∑ i : s, (q i : ℝ) * u i)
  have ht : Measurable T := Measurable.exp <| measurable_const.mul <|
    Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i.val)
  exact h.comp ht

theorem transfer (h : Laplace μ N V f X) (hi : ∀ n, IdentDistrib (X n) (Y n) μ μ) :
    Laplace μ N V f Y where
  integrable s q n θ :=
    (tilt (hi n) s q (θ*N n)).integrable_snd (h.integrable s q n θ)
  quadratic s q θ η hη := (h.quadratic s q θ η hη).mono fun n hn =>
    (tilt (hi n) s q (θ*N n)).integral_eq.symm.trans_le hn

theorem screened [IsProbabilityMeasure μ] (hn : Tendsto N atTop atTop)
    (hv : 0 ≤ v) (hu : v ≤ V)
    (h : ∀ (s : Finset ℕ) (q : s → ℚ), Nonempty (Screened (fun _ => μ)
      (fun n ω => ∑ i : s, (q i : ℝ) * X n ω i) N v (‖∑ i : s, (q i : ℝ) • f i‖^2))) :
    Laplace μ N V f X := by
  constructor
  · intro s q n θ
    obtain ⟨c⟩ := h s q
    exact (c.cell n).integrable _
  · intro s q θ η hη
    obtain ⟨c⟩ := h s q
    filter_upwards [c.mgf_bound hn hv (sq_nonneg _) θ hη,hn.eventually_ge_atTop (0:ℝ)]
      with n h' hn'
    refine h'.trans (Real.exp_le_exp.mpr ?_)
    gcongr

end Laplace
end Point.High
end Critical.Shield.Alarm
