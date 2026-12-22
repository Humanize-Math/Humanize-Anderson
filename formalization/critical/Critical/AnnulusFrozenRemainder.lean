import Critical.AnnulusFrozenState

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenRemainderFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
namespace Room
open Shot Shot.Backheat Tangent Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {i l n f o a b : ℕ} {u σ H η : ℝ} {μ : Measure (ℕ → Ω)}
  {h : s.Room w} {E : Set (ℕ → Ω)} {T : (ℕ → Ω) → Op}
local notation "touching" => fun x => h.frozen_touch l x \ E
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)

variable {c : ℝ} {v : Input} {V : (ℕ → Ω) → ℕ → Op}
local notation "E₀" => Real.exp (c*A)*H

theorem frozen_remainder (h : s.Room w)
    (ha : s.Account (Real.exp (2*A))) (hm : ((s.grid.k:ℝ)+1)*2 ≤ Real.exp (2*A))
    (hμ : μ ≤ ν₀) (hs : 0 < σ) (hh : 0 ≤ H) (hv : σ*‖kinetic v.2.1‖ ≤ (E₀))
    (hl : l < s.grid.k) (hi : i < l) (hp : FrozenCoarse (P:=P) i l μ V σ (E₀)) (η : ℝ) :
    ∃ (R Z : (ℕ → Ω) → ℝ), Measurable R ∧ (∀ z, 0 ≤ R z) ∧
      Bound ν₀ 128 R (Real.exp ((c+25-η)*A)*H) ∧ ∀ᵐ z ∂μ,
        (∀ r ∈ Finset.Icc i l, ‖V z r‖ ≤ Z z) ∧
        ∀ x, Real.exp (-η*A)*(σ*‖kinetic v.2.1‖) +
           σ*h.frozenEarly l (hi.trans hl) z x v (V z) η (Z z) ≤
          σ*Board.area s l i (sandwich (h.frozenFace (hi.trans hl)) z v.2.1 (V z i)) x + R z := by
  obtain ⟨Y,hY,hy,hb,hY'⟩ := frozen_state hμ hl hh hp
  have hh₀ : 0 ≤ (E₀) := by positivity
  let R z := Real.exp (-η*A)*(Real.exp (22*A)*((2*(E₀))+Y z))
  refine ⟨R,fun z => Y z/σ,measurable_const.mul (measurable_const.mul
    (measurable_const.add hY)),fun z => mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (Real.exp_pos _).le (add_nonneg (by positivity) (hy z))),?_,?_⟩
  · have hb' := ((Bound.constant (Real.norm_of_nonneg (by positivity : 0 ≤ 2*(E₀))).le).add
      hb (by decide : (128:ℕ) ≠ 0))
    have hb'' := (hb'.scale (Real.exp (22*A))).scale (Real.exp (-η*A))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (Real.exp_pos _).le,
      ←two_mul (E₀),←mul_assoc _ 2 (E₀),←add_mul] at hb''
    have hp₁ : 2+((s.grid.k:ℝ)+1)*2 ≤ Real.exp (3*A) := by
      have h₁ : 1 ≤ Real.exp (2*A) := Real.one_le_exp_iff.mpr (by have := s.pos; positivity)
      have h₂ : 3 ≤ Real.exp A := by linarith only [s.large,Real.add_one_le_exp A]
      rw [show 3*A=2*A+A by ring,Real.exp_add]
      nlinarith only [h₁,h₂,hm]
    refine hb''.mono ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hp₁ hh₀) (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_)
    rw [←mul_assoc,←mul_assoc,←mul_assoc,←Real.exp_add,←Real.exp_add,←Real.exp_add]
    ring_nf
  filter_upwards [hY'] with z hz
  refine ⟨fun r hr => (le_div_iff₀' hs).mpr (hz r hr),?_⟩
  intro x
  have h₁ := frozen_operator (h:=h) (v:=v) (V:=V) ha hs.le (hi.trans hl) z
  have h₂ := hz i (Finset.mem_Icc.mpr ⟨le_rfl,hi.le⟩)
  have h₃ : σ*‖kinetic v.2.1‖ ≤ Real.exp (10*A)*(Real.exp (11*A)*(E₀)) := by
    refine hv.trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact le_mul_of_one_le_left hh₀ (Real.one_le_exp_iff.mpr (by have := s.pos; positivity))
  have h₄ := h₁.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le) h₂) (Real.exp_pos _).le)
  unfold frozenEarly R
  dsimp only
  rw [mul_add,add_left_comm, mul_left_comm σ (Real.exp _),←mul_add (Real.exp _),
    mul_add σ,mul_left_comm σ 2,mul_div_cancel₀ _ hs.ne']
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  refine le_trans ?_ (Board.state_price_factor s.large (by positivity : 0 ≤ 2*(E₀)) (hy z))
  linarith only [h₃,h₄]

end Room
end Gauge
end Critical.Shield.Method.Vary
