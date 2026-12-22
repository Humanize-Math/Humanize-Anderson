import PaperAlignment.ShapeChordMarked

/-! Graph norm and a two-reference deterministic bound for a single
wave. Both reference matrices are the same, whereas the two physical
Hamiltonians may differ. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 430000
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
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

open Shield.Reset LinearFlow
local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1
local notation "t₀" => RealAxis.HeatSymbol.time (-y)
variable (h : (F.pinned r₀).Room w)
local notation "c₀" => h.contact p.bound p.arc
variable (U : Shield.Reset.Reference (h.contact p.bound p.arc))

local notation "R₀" => (t₀)/(β/2)

private theorem free_part (z : ℕ → Ω) (f : UnitTorusDomain) (v : State) :
    ‖kineticJet v f‖ ≤ 4*‖kinetic v‖ *
      (2*(‖U.operator z f‖ +
        (q.setup.potential/(F.pinned r₀).startTime+‖U.heat.L (-y)‖)*‖(f:UnitTorusL2)‖)) := by
  let j := F.grid.firstFace y
  let d := h.stage j
  have hh : ‖torusFreeGenerator 1 f‖ ≤ 2*‖d.ref.D f‖ := by
    have hu := norm_sub_norm_le (torusFreeGenerator 1 f) (d.ref.D f)
    rw [norm_sub_rev] at hu
    linarith only [hu,d.ref.near f]
  refine (kineticJet_bound v f).trans (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))) (by positivity))
  let V := (F.pinned r₀).potentialAt j w z
  let L := U.heat.L (-y)
  have he : d.ref.D f = U.operator z f -
      (V (f:UnitTorusL2) + L (f:UnitTorusL2)) := by
    rw [expand p h U,add_assoc,add_sub_cancel_right]
  have hb : ‖V‖ ≤ q.setup.potential/(F.pinned r₀).startTime := by
    rw [show V = _ from h.potential j z]
    exact h.bounded p.bound _
  rw [he,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans
    (add_le_add ((V.le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
      (L.le_opNorm _))))


def principalFee (v : Input) :=
  4*‖kinetic v.2.1‖*(2*(1+(q.setup.potential/(F.pinned r₀).startTime+
    ‖U.heat.L (-y)‖)*(R₀)))

theorem state_price (k : Grid 4) (z : ℕ → Ω) :
    ‖(markedState p h U k z : UnitTorusL2)‖ ≤ R₀ := by
  refine ((U.R z).le_opNorm _).trans ?_
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one k,mul_one]
  exact U.bound z

theorem principal_price (v : Input) (k : Grid 4) (z : ℕ → Ω) :
    ‖kineticJet v.2.1 (markedState p h U k z)‖ ≤ principalFee p h U v := by
  refine (free_part p h U z (markedState p h U k z) v.2.1).trans ?_
  rw [show U.operator z (markedState p h U k z) = e k from (U.inverse z).apply_inverse _,
    (torusOperatorMode_orthonormal 1).norm_eq_one k]
  have h₀ := q.setup.bound
  have h₁ := (F.pinned r₀).startTime_pos
  unfold principalFee
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (state_price p h U k z) (by positivity)))
    (by norm_num)) (by positivity)

theorem marked_price {t : ℝ} (g : (F.pinned r₁).Room (w + t • v))
    (V : Shield.Reset.Reference (g.contact (reroute p r₁).bound (reroute p r₁).arc))
    (hG : V.G = U.G) (ht : t ≠ 0) (k : Grid 4) (z : ℕ → Ω)
    {K : ℝ} (hd : ‖t⁻¹ • ((F.pinned r₁).potentialAt (k₀) (w+t • v) z -
      (F.pinned r₀).potentialAt (k₀) w z)‖ ≤ K) :
    |(markedMode (reroute p r₁) g V k z - markedMode p h U k z)/t| ≤
      (Reference.coefficient (t₀) U.G k)^2*((R₀)*(principalFee p h U v + K*(R₀))) := by
  let f := markedState p h U k z
  let D := t⁻¹ • ((F.pinned r₁).potentialAt (k₀) (w+t • v) z -
    (F.pinned r₀).potentialAt (k₀) w z)
  let X := kineticJet v.2.1 f + D (f:UnitTorusL2)
  have he : V.R z (e k + (t:ℂ) • X) = U.R z (e k) :=
    mode_step p h U g V hG ht k z
  rw [map_add,map_smul] at he
  have hh : V.R z (e k) - U.R z (e k) = -((t:ℂ) • V.R z X) := by
    rw [← he, sub_add_cancel_left]
  have hx : ‖X‖ ≤ principalFee p h U v + K*(R₀) :=
    (norm_add_le _ _).trans (add_le_add (principal_price p h U v k z)
      ((D.le_opNorm _).trans (mul_le_mul hd (state_price p h U k z)
        (norm_nonneg _) ((norm_nonneg _).trans hd))))
  have hb : ‖V.R z X‖ ≤ (R₀)*(principalFee p h U v + K*(R₀)) :=
    ((V.R z).le_opNorm _).trans (mul_le_mul (V.bound z) hx (norm_nonneg _)
      (div_nonneg (RealAxis.HeatSymbol.time_pos _).le (half_pos q.beta).le))
  dsimp only [markedMode,Meter.diagonal,Meter.entry]
  rw [hG,sub_sub_sub_cancel_right,← mul_sub,← Complex.sub_re,← inner_sub_right,
    hh,inner_neg_right,inner_smul_right,Complex.neg_re,Complex.re_ofReal_mul,
    mul_neg,neg_div,mul_div_assoc,mul_div_cancel_left₀ _ ht,abs_neg,abs_mul,
    abs_of_nonneg (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)) (sq_nonneg _)
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one k,one_mul]
  exact hb

end ShapeGauges
end Critical.Shield.Method.Vary
end