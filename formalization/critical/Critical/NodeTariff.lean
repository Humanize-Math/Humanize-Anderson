import Critical.CollarMean
import Critical.CollarSources
import Critical.ExtraLift

/-! Payment of a single quadratic entry after the local mean estimate.
Here t is the squared displacement radius, in physical units. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
variable {X Y J H K U d h x Q F g : ℝ}

def factorAt (C K : ℝ) :=
  9*(2*K*Real.sqrt (1+C)+2)^2*(4+4*(C+3)+(C+3)^2)

def tariff (C K H t d : ℝ) := factorAt C K * H^2 * d^4 / t

theorem tariff_pos (ht : 0 < t) (hc : 0 ≤ C) (K H d : ℝ) :
    0 ≤ tariff C K H t d := by
  unfold tariff factorAt
  positivity

theorem fee (ht : 0 < t) (hc : 0 ≤ C) (hh : 1 ≤ H) (hg : 0 ≤ g)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : U = d^2*Real.sqrt g)
    (hb : t*J ≤ (1+8*H^2)*((charge C K U)^2*cost C X Y)) :
    J ≤ tariff C K H t d*g*(1^3+X+Y) := by
  have he : cost C X Y ≤ (4+4*(C+3)+(C+3)^2)*(1^3+X+Y) := by
    rw [cost_form]
    linarith only [sq_nonneg (C+3),mul_nonneg (by positivity : 0 ≤ 4+4*(C+3)) (add_nonneg hx hy)]
  have h₀ : 1+8*H^2 ≤ 9*H^2 := by linarith only [show (1:ℝ) ≤ H^2 from one_le_pow₀ hh]
  apply le_of_mul_le_mul_left _ ht
  refine hb.trans ((mul_le_mul h₀ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (cost_nonneg hc hx hy)) (by positivity)).trans_eq ?_)
  rw [hz,charge,mul_pow,mul_pow,Real.sq_sqrt hg]
  unfold tariff factorAt
  field_simp
  ring

theorem average {J : ℝ → ℝ} {X Y : ℝ → UnitTorusOperator}
    (ht : 0 < t) (hc : 0 ≤ C) (hh : 1 ≤ H) (hg : 0 ≤ g)
    (hz : U = d^2*Real.sqrt g)
    (cx : Continuous X) (cy : Continuous Y)
    (hx : (∫ u in Set.Ioc (0:ℝ) h, ‖X u‖) ≤ h*Q)
    (hy : (∫ u in Set.Ioc (0:ℝ) h, ‖Y u‖) ≤ h*Q)
    (hm : ∀ u ∈ Set.Ioc (0:ℝ) h, t*J (x+u) ≤
      (1+8*H^2)*((charge C K U)^2*cost C ‖X u‖ ‖Y u‖))
    (hs : 2*tariff C K H t d*(1^3+2*Q) ≤ F) :
    Nonempty (ExtraLift.Collar J x h g F) := by
  refine ⟨⟨X,Y,tariff C K H t d,1,Q,tariff_pos ht hc K H d,
    cx.norm.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self,
    cy.norm.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self,hx,hy,?_,hs⟩⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact fee ht hc hh hg (norm_nonneg _) (norm_nonneg _) hz (hm u hu)

end Critical.Collar.Node
