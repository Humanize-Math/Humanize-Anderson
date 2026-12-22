import PaperAlignment.CommonIntegrals
import PaperAlignment.CommonHeat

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
variable {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

def paperHeatEntry (y : Contact (Space Ω) β) (hσ : 0 < σ) (hu : σ ≤ 1) :=
  legEntry y (leg y.a hσ hu y.positive)

def Schedule.insertionMean (s : Schedule W a n M) (y z : Contact (Space Ω) β)
    (hσ : 0 < σ) (hu : σ ≤ 1) (p : UnitTorus × UnitTorus) (i : ℕ) :=
  ∫ w, ∑ k ∈ Finset.range i, ‖s.legInsertion y z (leg y.a hσ hu y.positive) w p k‖ ∂supply P

theorem Common.kernel_mean (h : Common a b D)
    (sa : Schedule W a n M) (sb : Schedule W b n' M)
    (hy : Solution a i t y) (hz : Solution b j t z)
    (p : UnitTorus × UnitTorus) :
    (∫ w, ‖paperHeatEntry y hσ hu w p - paperHeatEntry z hσ hu w p‖ ∂supply P) ≤
      Real.exp t^2*D*(heatConstant σ/β)^2 +
      sb.insertionMean y z hσ hu p j + sa.insertionMean y z hσ hu p i := by
  have ha := hy.symbol.trans (h.symbol.trans hz.symbol.symm)
  have ht := neg_injective (hy.time.trans hz.time.symm)
  have hs : y.S = z.S := by rw [Contact.S,Contact.S,ht]
  have hl : leg y.a hσ hu y.positive = leg z.a hσ hu z.positive := by
    have h' (x x' : ℝ) (hx : 0 < x) (hx' : 0 < x') (he : x = x') :
        leg y.a hσ hu hx = leg z.a hσ hu hx' := by subst x'; rw [ha]
    exact h' _ _ _ _ hs
  let f := leg y.a hσ hu y.positive
  have hf : ∀ x, ‖f x‖ ≤ heatConstant σ/y.S^2 :=
    leg_bound y.a hσ hu y.positive hy.short
  have h₁ := (legEntry_integrable y f p P).sub' (legEntry_integrable z f p P)
  have h₂ : Integrable (fun w => ∑ k ∈ Finset.range j, ‖sb.legInsertion y z f w p k‖)
      (supply P) := integrable_finset_sum _ (fun k _ => sb.leg_insert_integrable ht hf p k)
  have h₃ : Integrable (fun w => ∑ k ∈ Finset.range i, ‖sa.legInsertion y z f w p k‖)
      (supply P) := integrable_finset_sum _ (fun k _ => sa.leg_insert_integrable ht hf p k)
  let R := y.S*D*(heatConstant σ/β)^2
  have hi : Integrable (fun w => R + ∑ k ∈ Finset.range j, ‖sb.legInsertion y z f w p k‖)
      (supply P) := (integrable_const R).add h₂
  rw [paperHeatEntry,paperHeatEntry,←hl]
  refine (integral_mono h₁.norm (hi.add h₃) (fun w =>
    h.kernel_bound sa sb hy hz w p hf)).trans_eq ?_
  simp only [Pi.add_apply,integral_add hi h₃,integral_add (integrable_const R) h₂,
    integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  have he : Real.exp t^2 = y.S := by rw [←hy.time]; rfl
  rw [he]
  rfl

end Critical.Shield.Reset
