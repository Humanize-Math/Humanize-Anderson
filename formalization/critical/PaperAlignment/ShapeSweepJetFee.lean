import PaperAlignment.ShapeSweepJetRegular
import Critical.AnnulusBallPeak
import Critical.AnnulusEvenSums
import Critical.TransitFreezeSquare

/-! A uniform square-integrable majorant at fixed cutoff. We pay for
the difference of the two mollified fields only once, at the input. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeSweepJetFee : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open RealAxis (Controlled)
variable {y X Z σ l : ℝ} {f : Fourier → ℝ}


def jointCharge (φ ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (X : ℝ) (i : Cutoff) (z : ℕ → Ω) :=
  4*X^8 + 8*‖ψ.sample (Seed.copy W 0) i.ε z - φ.sample (Seed.copy W 0) i.ε z‖

def ChargeBudget (φ ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (A : ℝ) : Prop :=
  ∀ i : Cutoff, A/2 ≤ i.length → i.length ≤ A+2 →
    Even.Bound ν₀ 2 (jointCharge φ ψ W (Real.exp (2*A)) i) (Real.exp (2*A)^9)

theorem charge_budget (φ ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    ∀ᶠ A in atTop, ChargeBudget φ ψ W A := by
  filter_upwards [Room.sample_precise (p := 2) (by decide) φ W,
    Room.sample_precise (p := 2) (by decide) ψ W,
    eventually_ge_atTop (256:ℝ)] with A ha hb hA
  intro i hi hu
  let X := Real.exp (2*A)
  have hx : 256 ≤ X := by unfold X; linarith only [hA,Real.add_one_le_exp (2*A)]
  have he : 1 ≤ X := by linarith only [hx]
  have hi' : 1/i.ε ≤ X := by
    rw [← Real.exp_log (one_div_pos.mpr i.positive)]
    exact Real.exp_le_exp.mpr (hu.trans (by linarith only [hA]))
  have hA' : A ≤ X := by unfold X; linarith only [hA,Real.add_one_le_exp (2*A)]
  have hc : A^2/i.ε^2 ≤ X^4 := by
    rw [← div_pow,← mul_one_div]
    exact (pow_le_pow_left₀ (by have := i.positive; positivity)
      (mul_le_mul hA' hi' (one_div_nonneg.mpr i.positive.le) (by positivity)) 2).trans_eq
        (by ring)
  have hf := (hb i hi hu).sub (ha i hi hu) (by decide)
  have hg := (hf.mono (add_le_add hc hc)).norm.scale 8
  have hd : Even.Bound ν₀ 2 (fun _ => 4*X^8) (4*X^8) :=
    Even.Bound.constant (Real.norm_of_nonneg (by positivity)).le
  refine (hd.add hg (by decide)).mono ?_
  change 4*X^8 + ‖(8:ℝ)‖*(X^4+X^4) ≤ X^9
  rw [Real.norm_of_nonneg (by norm_num),pow_succ X 8]
  linarith only [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ X^8),
    pow_le_pow_right₀ he (by decide : 4 ≤ 8),show 0 ≤ X^8 by positivity]

theorem charge_direction (p : (F.pinned r₀).Account X) (hv : ‖v‖ ≤ Real.exp (8*A)) :
    ‖v‖ ≤ X^4 := by
  rw [p.ambient,← Real.exp_nat_mul]
  convert hv using 2
  push_cast
  ring

theorem charge_covers (p : (F.pinned r₀).Account X) (h : (F.pinned r₁).Room w)
    (hv : ‖v‖ ≤ Real.exp (8*A)) (hl : |l| ≤ 1) (z : ℕ → Ω) :
    ‖v‖ ≤ jointCharge φ ψ W X h.data.i z ∧
    inputFee h v l z ≤ jointCharge φ ψ W X h.data.i z := by
  have hr := charge_direction p hv
  have hn := p.pos
  have hx := pow_le_pow_right₀ p.one (by decide : 4 ≤ 8)
  have h₁ := (norm_fst_le v.2).trans ((norm_snd_le v).trans hr)
  have h₂ := (norm_snd_le v.2.1).trans h₁
  have h₃ := (norm_fst_le v.2.1.2).trans h₂
  have h₄ := (norm_snd_le v.2.1.2).trans h₂
  have h₅ := (norm_fst_le v.2.1).trans h₁
  rw [Real.norm_eq_abs] at h₃ h₅
  have ht : B/h.data.i.ε^2/(Real.pi/Real.sqrt (A+2)) ≤ X^4 := by
    rw [div_eq_mul_inv (B/h.data.i.ε^2)]
    exact (mul_le_mul (h.maximum.trans p.ceiling) p.bottom (by positivity)
      (by positivity)).trans_eq (by ring)
  have hb : (F.pinned r₁).reserve ≤ X^4 := p.reserve
  have hG := mul_le_mul h₄ hb (reserve_nn _) (by positivity)
  have hV := mul_le_mul ht h₃ (abs_nonneg _) (by positivity)
  have hg := mul_le_mul h.coupling_max hl (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 8)
  let Y := ‖ψ.sample (Seed.copy W 0) h.data.i.ε z - φ.sample (Seed.copy W 0) h.data.i.ε z‖
  have hy : 0 ≤ Y := norm_nonneg _
  unfold jointCharge
  constructor
  · exact (hr.trans hx).trans ((le_mul_of_one_le_left (by positivity) (by norm_num :
      (1:ℝ) ≤ 4)).trans (le_add_of_nonneg_right (by positivity)))
  unfold inputFee
  linarith only [hG,hV,h₅,hx,mul_le_mul_of_nonneg_right hg hy,show 0 ≤ X^8 by positivity]

end ShapeGauges
end Critical.Shield.Method.Vary
end
