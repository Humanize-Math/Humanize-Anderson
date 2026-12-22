import Critical.TangentFlowGuardTerms
import Critical.AnnulusPointSymbol
import Critical.TangentFlowStencil


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowGuardMeanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Match (project tensor indices)
open TwoLoop.Return.Difference.Fourth
open Set
local notation "F" => (I → ℝ)
variable {f g : F} {U : ℝ → F} {A B C D s : ℝ}

/-! The deterministic bound on a discarded mark is coarse. Its price after
passing to the physical mean, kinetic projection and fourth remainder
loses only one inverse power of the squared radius. -/

theorem opposite_frequency (k : I) : frequency (-k) = frequency k := by
  unfold frequency
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [periodicFrequency,gridPoint,Pi.neg_apply]
  push_cast
  ring

theorem Variation.of_raw (hd : 0 ≤ D) (hs : 0 < s) (hu : s ≤ 1)
    (hf : ∀ k, |f k| ≤ D*(1+frequency k)^2) :
    Variation f s s (400000*D/s) := by
  have hz : |f 0| ≤ D := by simpa [frequency,periodicFrequency,gridPoint] using hf 0
  have hp : ‖project f‖ ≤ 70000*D := by
    refine Shield.Method.Vary.Gauge.project_small ?_
    intro k hk
    change frequency k ≤ 128 at hk
    have hn : 0 ≤ frequency k := squareSum_nonneg _
    have hl : D*(1+frequency k)^2 ≤ D*(1+128)^2 := by gcongr
    have hm := hf (-k)
    rw [opposite_frequency] at hm
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith only [hz,(hf k).trans hl,hm.trans hl,hd]
  have hD : 400000*D ≤ 400000*D/s := (le_div_iff₀ hs).mpr
    (mul_le_of_le_one_right (by positivity) hu)
  refine ⟨by positivity,?_,hp.trans (le_trans ?_ hD),⟨by positivity,?_⟩⟩
  · exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans
      (hz.trans (le_trans (by linarith) hD))
  · linarith
  intro k
  have hn : 0 ≤ frequency k := squareSum_nonneg _
  have hb : 1+frequency k ≤ (1+frequency k)^2 := by nlinarith
  have h₀ : D ≤ D*(1+frequency k)^2 := le_mul_of_one_le_right hd (by linarith)
  have he : 4*‖project f‖*(1+frequency k) ≤ 4*(70000*D)*(1+frequency k)^2 :=
    mul_le_mul (by gcongr) hb (by positivity) (by positivity)
  rw [remainder,show s*(400000*D/s) = 400000*D by field_simp]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _)
    ((Reading.bowl_bound _ _).trans he)).trans ?_)
  linarith only [hf k,hz,h₀,hd]

end Critical.Tangent.Cubic
