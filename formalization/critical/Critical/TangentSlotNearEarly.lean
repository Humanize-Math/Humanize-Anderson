import Critical.TangentSlotSides
import Critical.TangentSlotNearJet
import Critical.TransitArcJetForm
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance slotNearEarlyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {k : I} {C D r t : ℝ}
local notation "State" => Trajectory.Body
variable {Q : KineticMatrix}

open Cubic (Channels readings)
open Cubic.Warm

open Rings

variable {E P : ℝ} {x y : UnitTorus} {z z' : Z} {f g : H}

/-- The order-two part and order-zero part have different physical dimensions. -/
structure EarlyLeg (z : Z) (f : H) (x : UnitTorus) (r P E : ℝ) : Prop where
  main : ‖a.G z f‖ ≤ P/a.S
  graph : 2*‖torusFreeGenerator 1 (lift a z f)‖ ≤ P/a.S^2
  tail : ∃ u : UnitTorusDomain, Alarm.Inside (u:H) x r ∧ ‖a.G z f-(u:H)‖ ≤ E/a.S

theorem early_graph (hp : 1 ≤ P) (hV : ‖a.b.V z‖ ≤ P/a.S)
    (hf : ‖f‖ ≤ P/a.S^2) (hg : ‖a.G z f‖ ≤ P/a.S) :
    2*‖torusFreeGenerator 1 (lift a z f)‖ ≤ 12*P^2/a.S^2 := by
  let u := lift a z f
  let L := a.a.L a.s
  have hh : ‖torusFreeGenerator 1 u‖ ≤ 2*‖a.b.ref.D u‖ := by
    have hu := norm_sub_norm_le (torusFreeGenerator 1 u) (a.b.ref.D u)
    rw [norm_sub_rev] at hu
    linarith only [hu,a.b.ref.near u]
  have he : a.b.ref.D u = f - (a.b.V z (a.G z f) + L (a.G z f)) := by
    have he : a.T z u = f := (a.inverse z).apply_inverse f
    rw [Contact.T,RealAxis.HeatSymbol.screened_apply,Sample.apply,add_assoc] at he
    exact eq_sub_of_add_eq he
  have hs := a.positive
  have hp₀ := zero_le_one.trans hp
  have hL : ‖L‖ ≤ P/a.S := by
    unfold L RealAxis.HeatSymbol.L
    exact (torusFourierMultiplier_norm_le _ _ _).trans
      (by rw [←one_div]; exact div_le_div_of_nonneg_right hp hs.le)
  have he' : ‖a.b.ref.D u‖ ≤ P/a.S^2+(P/a.S*(P/a.S)+P/a.S*(P/a.S)) := by
    have hn : 0 ≤ P/a.S := (norm_nonneg _).trans hg
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add hf
      ((norm_add_le _ _).trans (add_le_add
        (((a.b.V z).le_of_opNorm_le hV _).trans (mul_le_mul_of_nonneg_left hg hn))
        ((L.le_of_opNorm_le hL _).trans (mul_le_mul_of_nonneg_left hg hn)))))
  have hu : P/a.S^2 ≤ P^2/a.S^2 := div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  rw [←sq,div_pow] at he'
  change 2*‖torusFreeGenerator 1 u‖ ≤ 12*P^2/a.S^2
  rw [mul_div_assoc]
  linarith only [hh,he',hu]

variable {a}

theorem early_far (v : State) (T : Op) {J : ℝ} (hJ : 0 < J)
    (hr : 0 < r) (hu : 9*(256*r) ≤ 1) (hs : a.S ≤ r^2)
    (hp : 1 ≤ P) (hE : 0 ≤ E) (he : E ≤ 1)
    (hf : EarlyLeg a z f x r P E) (hg : EarlyLeg a z g y r P E)
    (hd : 32769*r < dist x y)
    (hT : ∀ u v : UnitTorusDomain, Alarm.Inside (u:H) x r →
      Alarm.Inside (v:H) y r → ⟪(u:H),T (v:H)⟫_ℂ = 0) :
    ‖slotOutput a z v T f g‖ ≤
      16*(J+‖kinetic v‖)*((24*ringGain^2+2)*P^2*Real.sqrt E/a.S^3) +
        3*(P/a.S)*(E/a.S)*‖T‖ := by
  obtain ⟨u,hu',hv'⟩ := hf.tail
  obtain ⟨w,hw',hw⟩ := hg.tail
  have hh : ‖⟪a.G z f,kineticJet v (lift a z g)⟫_ℂ‖ ≤
      16*(J+‖kinetic v‖)*((24*ringGain^2+2)*P^2*Real.sqrt E/a.S^3) := by
    rw [← inner_conj_symm, RCLike.norm_conj]
    exact jet_scaled (u:=lift a z g) (v:=lift a z f) (f:=(w:H)) (g:=(u:H))
      v hJ a.positive hs hr hu hp he hg.main hg.graph hf.graph hw' hu' hw hv'
      (by rw [dist_comm]; exact hd)
  have hs' := a.positive
  have h₁ := pivot_pair T (div_nonneg (zero_le_one.trans hp) hs'.le)
    (div_nonneg hE hs'.le) (div_le_div_of_nonneg_right (he.trans hp) hs'.le)
    hf.main hg.main hv' hw (hT u w hu' hw')
  change ‖⟪a.G z f,kineticJet v (lift a z g) + T (a.G z g)⟫_ℂ‖ ≤ _
  rw [inner_add_right]
  exact (norm_add_le _ _).trans (add_le_add hh h₁)

end Critical.Shield.Method.Vary.Gauge.Shot
