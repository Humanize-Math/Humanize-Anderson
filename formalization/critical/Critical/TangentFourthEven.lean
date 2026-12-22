import Critical.TangentFourthLeading
import Critical.TangentFourthMoments

noncomputable section
namespace Critical.TwoLoop.Return.Difference.Fourth
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovFourthEvenFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
variable {ε τ C D A B T R : ℝ} {F G : I → ℂ} {Q : KineticMatrix}

open TwoLoop.Physical (bowl bowl_even bowl_zero)
open Tangent.Match (project)
variable {f g : I → ℝ} {a b k : I}


def even : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun f k := (f k+f (-k))/2
  map_add' f g := by
    funext k
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    funext k
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

theorem even_apply (f : I → ℝ) (k : I) : even f k = (f k+f (-k))/2 := rfl

theorem even_zero (f : I → ℝ) : even f 0 = f 0 := by
  rw [even_apply,neg_zero,add_self_div_two]

theorem even_neg (f : I → ℝ) (k : I) : even f (-k) = even f k := by
  rw [even_apply,even_apply,neg_neg,add_comm]

theorem even_project (f : I → ℝ) : project (even f) = project f := by
  funext i
  simp only [project,LinearMap.coe_mk,AddHom.coe_mk,Physical.matrix,Matrix.of_apply,
    Critical.Coordinates.extract,Physical.diff,even_apply,neg_neg,neg_zero]
  split <;> ring

theorem even_mode (m : UnitTorusMollifier) (ε τ : ℝ) (Q : KineticMatrix) (γ v : ℝ) :
    even (mode m ε τ Q γ v) = mode m ε τ Q γ v := by
  funext k
  rw [even_apply,mode_even,add_self_div_two]

theorem iter_neg (ds : List I) (f : I → ℝ) :
    iter ds (fun k => f (-k)) = fun k => iter (ds.map Neg.neg) f (-k) := by
  induction ds generalizing f with
  | nil => rfl
  | cons d ds ih =>
    simp only [iter,List.map_cons]
    rw [show diff d (fun k => f (-k)) = (fun k => diff (-d) f (-k)) by
      funext k;rw [diff,diff,neg_add]]
    exact ih _

theorem tariff_neg (ds : List I) : tariff (ds.map Neg.neg) = tariff ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [tariff,List.map_cons,List.prod_cons,cost_neg] at ih ⊢
    rw [ih]

theorem Control.even (h : Control f T) : Estimate (Fourth.even f) (20480*T) := by
  refine Control.estimate ?_ (even_neg _)
  intro ds hd k
  have he : Fourth.even f = fun j => (2:ℝ)⁻¹*(f j+f (-j)) := by
    funext j
    rw [even_apply,div_eq_inv_mul]
  rw [he,iter_scale,iter_add,iter_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2⁻¹)]
  have hn := h (ds.map Neg.neg) (by rwa [List.length_map]) (-k)
  rw [tariff_neg] at hn
  linarith only [(abs_add_le _ _).trans (add_le_add (h ds hd k) hn)]

theorem Estimate.weaken (h : Estimate f A) (he : A ≤ B) : Estimate f B :=
  ⟨h.pos.trans he,fun k => (h.test k).trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))⟩

theorem Estimate.read_even (h : Estimate (even f) A) (k : I) :
    |(f k+f (-k))/2 - f 0 - bowl (Tangent.Match.tensor (project f)) k| ≤
      A*(1+frequency k)^2 := by
  simpa only [remainder,even_project,even_zero,even_apply,neg_zero,add_self_div_two]
    using h.test k

open Trajectory.FirstContact.Outer.Block

theorem lifted {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω} {U : Ω → I → ℝ}
    (h : Trajectory.FirstContact.Outer.Block.Fourth P Set.univ τ C U)
    (hi : ∀ k, Integrable (fun z => U z k) (P : Measure Ω))
    (hf : ∀ k, (∫ z, U z k ∂(P : Measure Ω)) = f k) :
    Estimate (even f) (20480*(C*τ^4)) := by
  have hh := h.projected (fun k => (hi k).integrableOn)
  simp only [setIntegral_univ,hf] at hh
  exact hh.even

end Critical.TwoLoop.Return.Difference.Fourth

