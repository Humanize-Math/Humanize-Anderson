import PaperAlignment.ShapeAlarmCubicTail
import PaperAlignment.ShapeAlarmCubicApply
import Critical.TangentThirdFixedColumns

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmCubicAngular : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 725000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
open Tangent Gauge.Shot
open Outer.Residual
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "s₀" => (F.pinned r₀)
variable {y l R L K C J M τ σ ρ κ : ℝ} {E : Set (ℕ → Ω)}
  {x x' : UnitTorus} {f g : H}

open Tangent.Match Tangent.Radii Tangent.Origin TwoLoop.Physical
open Gauge.Room Outer.Modulation Alarm.OffBall.Collar Outer
local notation "ν₁" => Seed.product P


local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1
variable (h : (F.pinned r₀).Room w)

def angularExcess (j : ℕ) (z : ℕ → Ω) :=
  h.velocity 0 z (h.shapeJet φ ψ 0 1 z) j - h.shapeJet φ ψ 0 1 z

theorem pay_angular_excess {ξ : ℝ} (i k : I) (hw : ∀ᶠ u in 𝓝 w, (s₀).Room u) (p : Fit N A ξ)
    (hj : j ≤ F.grid.k) (hy : y ∈ F.grid.arc j)
    (ht : (h.contact hj hy).S = Tangent.Radii.radius N A ξ 0 ^ 2)
    (hu : β ≤ 1) (hx : 2 ≤ allowance β A)
    (hh : fixedPrice q B*A ≤ allowance β A)
    (hj' : (1+amplification m)^j ≤ allowance β A)
    (he : E ⊆ h.safe j)
    (hp : Paid (Seed.product P) (Eᶜ.indicator
      (fun z => ((h.safe j).indicator (inputFee h 0 1) z)^2)) (2*Real.exp (-800*A))) :
    let a := h.contact hj hy
    let V := fun z => Outer.Residual.variation a (angularExcess h j z) z (e i) (e k)
    Paid (Seed.product P) (fun z => ‖(h.safe j).indicator V z - E.indicator V z‖^2)
      (Real.exp (-100*A)^2) := by
  intro a V
  let X := allowance β A
  have hX : 0 < X := Real.exp_pos _
  have h₀ : (X^4)^2 * (2*Real.exp (-800*A)) ≤ Real.exp (-100*A)^2 := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (sq_nonneg _))
      (Real.exp_pos _).le).trans ?_
    unfold X allowance
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,
      ← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    linarith only [(s₀).pos,mul_le_mul_of_nonneg_right hu (s₀).pos.le]
  refine ((hp.mul (sq_nonneg (X^4))).raise h₀).mono ?_
  obtain ⟨d⟩ := shapeDrive_exists hw (show (0:Input).1 = 0 from rfl) 1
  filter_upwards [d.excess_bound hw hj] with z hz
  rw [abs_of_nonneg (sq_nonneg _)]
  by_cases hs : z ∈ h.safe j
  · rw [indicator_of_mem hs]
    by_cases h₁ : z ∈ E
    · rw [indicator_of_mem h₁,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      exact abs_nonneg _
    rw [indicator_of_not_mem h₁,sub_zero,indicator_of_mem (show z ∈ Eᶜ from h₁),
      indicator_of_mem hs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),← mul_pow]
    have hs' := (h.slot_state i p hj hy ht z).trans hh
    have hs'' := (h.slot_state k p hj hy ht z).trans hh
    have hg : 0 ≤ inputFee h 0 1 z := inputFee_nonneg h 0 1 z
    have h₁' : ‖angularExcess h j z‖ ≤ X*X*inputFee h 0 1 z :=
      (hz hs).trans (mul_le_mul_of_nonneg_right (mul_le_mul hx hj'
        (by have := amplification_nonneg m;positivity) hX.le) hg)
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
      ((mul_le_mul hs' (((angularExcess h j z).le_opNorm _).trans
        (mul_le_mul h₁' hs'' (norm_nonneg _) (by positivity))) (norm_nonneg _) hX.le).trans_eq
        (by ring))) 2
  rw [indicator_of_not_mem hs,indicator_of_not_mem (mt (@he z) hs),sub_zero,
    norm_zero,zero_pow (by decide : 2 ≠ 0)]
  exact abs_nonneg _


def AngularEarly (hj : j ≤ F.grid.k) (hy : y ∈ F.grid.arc j) (t : ℝ) :=
  let b := h.contact hj hy
  ∃ χ : I → I → (ℕ → Ω) → ℂ,
    (∀ a k, InFourth (Seed.product P) (χ a k)) ∧
    (∀ a k, Paid (Seed.product P) (fun z =>
      ‖(h.safe j).indicator (fun z => Outer.Residual.variation b (angularExcess h j z) z (e a) (e k)) z -
        χ a k z‖^2) (Real.exp (-100*A)^2)) ∧
    Tangent.Cubic.Price b.S (t^(-240:ℤ)) (assembled (Seed.product P) b.field χ)

theorem angular_column (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (p : Fit N A θ), w ∈ Plate β J A →
    let s := F.pinned r₀
    let h := hw.self_of_nhds
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    AngularEarly h r.bound r.arc (root N) := by
  obtain ⟨U,hU,h₀⟩ := angular_envelope W φ ψ m B J
  obtain ⟨D,hD⟩ := eventually_atTop.mp ((allowance_length q.beta).and
    ((allowance_poly q.beta  ((4*U+2)*(Real.exp 1)^2) 1).and
      (allowance_poly q.beta (fixedPrice q B) 1)))
  filter_upwards [shape_third_velocity W φ ψ m hprof B J hu,h₀,eventually_ge_atTop D,
    shape_velocity_allowance W m B] with N hn hl hh ht
  intro A θ F r₀ w hw p hp s h r σ j ha hs
  let b := h.contact r.bound r.arc
  obtain ⟨hx,hb,hr⟩ := hD _ (hh.trans p.low)
  rw [pow_one] at hb hr
  have hv : 0 < σ := p.pos (Nat.zero_le _)
  have heq : b.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hv]
  obtain ⟨Y,hm,hy,hu',hv'⟩ := hl h hp p
  have hsafe := h.safe_meas r.bound
  obtain ⟨S,hS,he,hp',h₁,h₂⟩ := angular_split h hsafe hs (p.positive.le.trans p.low)
    (by positivity) (h.cap_weight hp p hU hb) hm hy hu' hv'
  have h₃ := hn hw p hp ha hS he hp' 0 1 rfl h₁
  obtain ⟨χ,hχ,heq',hf⟩ := h₃
  refine ⟨χ,hχ,fun i k => ?_,hf⟩
  have hi : j < s.grid.k := Shot.initial_index p hu s
  apply (pay_angular_excess h i k hw p r.bound r.arc heq (by linarith only [hu]) hx.big hr
      (ht s p j hi ((s.grid.onArc r.bound r.arc).before.trans_eq heq)) he h₂).mono
  filter_upwards [heq' i k] with z hz
  rw [hz]
  exact le_rfl
end ShapeGauges
end Critical.Shield.Method.Vary
end
