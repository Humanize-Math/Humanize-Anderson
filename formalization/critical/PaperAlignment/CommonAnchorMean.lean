import PaperAlignment.CommonAnchorIntegrals

/-! Resolvent comparison at an arbitrary common measurement matrix. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAnchorMeanUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {q' : Plan β} {m' : Method q'.setup}
variable {b : Course (Space Ω) m'} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open MatrixSmoothing
variable {σ A : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1}

variable {f : UnitTorus → UnitTorusL2} {U : Reference y} {V : Reference z} {γ : ℝ}

def Schedule.anchorMean (s : Schedule W a n M) {y z : Contact (Space Ω) β} (U : Reference y) (V : Reference z)
    (hσ : 0 < σ) (hu : σ ≤ 1) (p : UnitTorus × UnitTorus) (i : ℕ) :=
  ∫ w, ∑ k ∈ Finset.range i, ‖s.anchorInsertion U V (leg U.heat hσ hu y.positive) w p k‖ ∂supply P

variable (hσ hu) in
theorem Across.anchor_mean (h : Across a b D) (hH : U.heat = V.heat)
    (sa : Schedule W a n M) (sb : Schedule W b n' M)
    (hy : Solution a i t y) (hz : Solution b j t z)
    (p : UnitTorus × UnitTorus) :
    (∫ w, ‖anchorEntry U hσ hu w p - anchorEntry V hσ hu w p‖ ∂supply P) ≤
      Real.exp t^2*D*(heatConstant (σ/2)/β)^2 +
      sb.anchorMean U V hσ hu p j + sa.anchorMean U V hσ hu p i := by
  have ht := neg_injective (hy.time.trans hz.time.symm)
  have hs : y.S = z.S := by rw [Contact.S,Contact.S,ht]
  have hl : leg U.heat hσ hu y.positive = leg V.heat hσ hu z.positive := by
    have h' (x x' : ℝ) (hx : 0 < x) (hx' : 0 < x') (he : x = x') :
        leg U.heat hσ hu hx = leg V.heat hσ hu hx' := by subst x'; rw [hH]
    exact h' _ _ _ _ hs
  let f := leg U.heat hσ hu y.positive
  have hf : ∀ x, ‖f x‖ ≤ heatConstant (σ/2)/(2*y.S^2) :=
    anchorLegBound U hσ hu hy.short
  have h₁ := (anchorForm_integrable U f p P).sub' (anchorForm_integrable V f p P)
  have h₂ : Integrable (fun w => ∑ k ∈ Finset.range j, ‖sb.anchorInsertion U V f w p k‖)
      (supply P) := integrable_finset_sum _ (fun k _ => sb.anchor_insert_integrable U V ht hf p k)
  have h₃ : Integrable (fun w => ∑ k ∈ Finset.range i, ‖sa.anchorInsertion U V f w p k‖)
      (supply P) := integrable_finset_sum _ (fun k _ => sa.anchor_insert_integrable U V ht hf p k)
  let R := y.S*D*(heatConstant (σ/2)/β)^2
  have hi : Integrable (fun w => R + ∑ k ∈ Finset.range j, ‖sb.anchorInsertion U V f w p k‖)
      (supply P) := (integrable_const R).add h₂
  change (∫ w, ‖anchorForm U (leg U.heat hσ hu y.positive) w p -
    anchorForm V (leg V.heat hσ hu z.positive) w p‖ ∂supply P) ≤ _
  rw [←hl]
  refine (integral_mono h₁.norm (hi.add h₃) (fun w =>
    h.anchor_bound hH sa sb hy hz w p hf)).trans_eq ?_
  simp only [Pi.add_apply,integral_add hi h₃,integral_add (integrable_const R) h₂,
    integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  have he : Real.exp t^2 = y.S := by rw [←hy.time]; rfl
  rw [he]
  rfl

end Critical.Shield.Reset
