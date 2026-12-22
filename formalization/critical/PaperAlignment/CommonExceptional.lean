import PaperAlignment.CommonLayer
import PaperAlignment.CommonEnvelope

/-! Resolvent form of the rescaled kernel difference. The two insertion
histories enter linearly, with opposite signs. -/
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


open MatrixSmoothing
variable {σ γ : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1} {p : UnitTorus × UnitTorus}

theorem exceptional_average {F G : Space Ω → ℝ} {E E' : Set (Space Ω)}
    (hf : Integrable F (supply P)) (hg : Integrable G (supply P))
    (hC : 0 ≤ C) (h : ∀ w, F w ≤ C) (hn : ∀ w, 0 ≤ G w)
    (he : MeasurableSet E) (he' : MeasurableSet E')
    (hp : (supply P).real E ≤ D) (hp' : (supply P).real E' ≤ D)
    (hh : ∀ w ∉ E, w ∉ E' → F w ≤ G w) :
    (∫ w, F w ∂supply P) ≤ (∫ w, G w ∂supply P) + 2*C*D := by
  let g := E.indicator (fun _ => C)
  let g' := E'.indicator (fun _ => C)
  have hi : Integrable g (supply P) := (integrable_const _).indicator he
  have hi' : Integrable g' (supply P) := (integrable_const _).indicator he'
  have hb (w) : F w ≤ G w+(g w+g' w) := by
    have hu : 0 ≤ g w := Set.indicator_nonneg (fun _ _ => hC) _
    have hv : 0 ≤ g' w := Set.indicator_nonneg (fun _ _ => hC) _
    by_cases hw : w ∈ E
    · have h₀ : g w = C := indicator_of_mem hw _
      linarith only [h w, hn w,h₀,hv]
    by_cases hw' : w ∈ E'
    · have h₀ : g' w = C := indicator_of_mem hw' _
      linarith only [h w, hn w,h₀,hu]
    exact (hh w hw hw').trans (le_add_of_nonneg_right (add_nonneg hu hv))
  refine (integral_mono hf (hg.add (hi.add hi')) hb).trans ?_
  have hi'' : Integrable (fun w => g w + g' w) (supply P) := hi.add hi'
  simp only [Pi.add_apply]
  rw [integral_add hg hi'',integral_add hi hi']
  unfold g g'
  rw [integral_indicator he,integral_indicator he',setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul]
  exact add_le_add le_rfl ((add_le_add (mul_le_mul_of_nonneg_right hp hC)
    (mul_le_mul_of_nonneg_right hp' hC)).trans_eq (by ring))

theorem Schedule.leg_insert_absolute (s : Schedule W a n M)
    (ht : y.s = z.s) (hs : y.S ≤ 1) (p : UnitTorus × UnitTorus)
    (w : Space Ω) (k : ℕ) :
    ‖s.legInsertion y z (leg y.a hσ hu y.positive) w p k‖ ≤
      y.S*(q.setup.M/a.r.t (k+1))*(heatConstant σ/β)^2 := by
  rw [s.leg_insert_eq]
  refine legCost_initial ht w p (leg_bound y.a hσ hu y.positive hs) ?_
  rw [s.update,add_sub_cancel_left]
  have hc := (Screen.multiplication_mask _ ((sheet W a n k).range w)).correction_norm
    q.setup.M (a.r.t (k+1)) (Sync.heat (a.r.pos (k+1)) s.pos)
  have hi := a.r.pos (k+1)
  have hh := Screen.CutHeat.of_radius (div_pos hi (sq_pos_of_pos s.pos))
    (show 0 < Real.sqrt (a.r.t (k+1))/20 by positivity)
    (χ_measurable _) (χ_range _) (χ_inner hi)
  have hn : ‖Sync.heat hi s.pos‖ ≤ 1 := hh.contract
  rw [abs_of_nonneg (div_nonneg q.setup.nonneg hi.le)] at hc
  exact hc.trans (mul_le_of_le_one_right (div_nonneg q.setup.nonneg hi.le)
    (pow_le_one₀ (norm_nonneg _) hn))

end Critical.Shield.Reset
