import Critical.TransitArcCellChord

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcReplayChordFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcReplayChordTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 530000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {f g : H} {A B C D r : ℝ} {X : Ω → ℂ}

open TwoLoop.Return
open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
local notation "Z₀" => Tape 0
variable {R : ℝ} {x y : UnitTorus} {T₀ : Ω → Z₀}
variable {V S W : Z₀ → Op}


variable {S₀ S₁ Q : Op} {d h τ J : ℝ}

variable {S₂ : Op} {K : H → H} {U₀ : ℝ}


variable {S : Op} {u : ℝ} {Y : H → H}

def drivenPrice (J L E : ℝ) := J*L + 2*J*L^2 + J*E

theorem driven_bound (hj : 0 ≤ J) (hl : 0 ≤ L) (hb : 0 ≤ E)
    (hn : ‖S₁‖ ≤ w^2*J) (hk : ∀ f : H, ‖K f‖ ≤ L*‖f‖)
    (he : ∀ f : H, ((u⁻¹:ℝ):ℂ) • (S₁ f - S₀ f) = S₁ (K f)) :
    ‖((u⁻¹:ℝ):ℂ) • (S₁-S₀)‖ ≤ w^2*drivenPrice J L E := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by unfold drivenPrice; positivity) ?_
  intro f
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,he]
  refine (S₁.le_of_opNorm_le hn _).trans ((mul_le_mul_of_nonneg_left (hk f)
    (by positivity)).trans ?_)
  rw [← mul_assoc,mul_assoc (w^2)]
  have hh : J*L ≤ drivenPrice J L E :=
    (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  gcongr

theorem driven_approx (hu : 0 < u) (hj : 0 ≤ J) (hl : 0 ≤ L) (hb : 0 ≤ E)
    (hn : ‖S₁‖ ≤ w^2*J) (hk : ∀ f : H, ‖K f‖ ≤ L*‖f‖)
    (he : ∀ f : H, ((u⁻¹:ℝ):ℂ) • (S₁ f - S₀ f) = S₁ (K f))
    (hr : Rapid S₀ w C κ) (hs : Rapid S₁ w C κ)
    (hh : ∀ h : ℝ, 0 < h → u ≤ h → h ≤ τ →
      ∃ (S₂ : Op) (Y : H → H), Rapid S₂ w C κ ∧ ‖S₂‖ ≤ w^2*J ∧
        (∀ f, ‖Y f‖ ≤ L*‖f‖) ∧ (∀ f, ‖K f-Y f‖ ≤ E*h*‖f‖) ∧
        ∀ f : H, ((h⁻¹:ℝ):ℂ) • (S₂ f - S₀ f) = S₂ (Y f)) :
    Approximable (((u⁻¹:ℝ):ℂ) • (S₁-S₀)) w (drivenPrice J L E) C κ τ := by
  intro h hp ht
  rcases le_total h u with h₀|h₀
  · refine ⟨S₀,S₁,u⁻¹,hr,hs,?_,fun f => ?_⟩
    · rw [abs_inv,abs_of_pos hu,← one_div]
      exact one_div_le_one_div_of_le hp h₀
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,sub_self,norm_zero]
    unfold drivenPrice
    positivity
  obtain ⟨S₂,Y,hr',hn',hk',hf,he'⟩ := hh h hp h₀ ht
  have hj' := cell_shift_norm (inv_ne_zero hu.ne') hl hn he hk
  have hk'' := cell_shift_norm (inv_ne_zero hp.ne') hl hn' he' hk'
  rw [abs_inv,abs_of_pos hu,one_div,inv_inv] at hj'
  rw [abs_inv,abs_of_pos hp,one_div,inv_inv] at hk''
  have hm : ‖S₁-S₂‖ ≤ h*(w^2*J*L)+h*(w^2*J*L) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ S₀ _).trans ?_
    rw [norm_sub_rev S₀ S₂]
    exact add_le_add (hj'.trans (mul_le_mul_of_nonneg_right h₀ (by positivity))) hk''
  refine ⟨S₀,S₂,h⁻¹,hr,hr',by rw [abs_inv,abs_of_pos hp,one_div],fun f => ?_⟩
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,he,he']
  refine (norm_sub_le_norm_sub_add_norm_sub _ (S₂ (K f)) _).trans ?_
  rw [← ContinuousLinearMap.sub_apply,← map_sub]
  refine (add_le_add (((S₁-S₂).le_of_opNorm_le hm _).trans
    (mul_le_mul_of_nonneg_left (hk _) (by positivity)))
    ((S₂.le_of_opNorm_le hn' _).trans (mul_le_mul_of_nonneg_left (hf _) (by positivity)))).trans ?_
  refine le_trans (b := w^2*(2*J*L^2+J*E)*h*‖f‖) (by exact le_of_eq (by ring)) ?_
  have h₃ : 2*J*L^2+J*E ≤ drivenPrice J L E :=
    add_le_add (le_add_of_nonneg_left (by positivity)) le_rfl
  gcongr

end Residual
end Critical.Trajectory.FirstContact.Outer
