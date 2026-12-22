import PaperAlignment.EarlierJumps

/-! Jump coefficients compare at the physical radius, independently of the size of the bare potential. -/

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body Shot
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000

local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
local notation "State" => Trajectory.Body
variable {Ω : Type} [MeasurableSpace Ω] {β C δ S R r L D K : ℝ} {a : Contact (ℕ → Ω) β}
  {z z' : ℕ → Ω} {u x : UnitTorus} {p : PT}

theorem earlier_jump_normal (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (T : Op) (p : PT) :
    Reading.jump a z T p = ((a.S^3:ℝ):ℂ) *
      ⟪a.G z (normalPulse a p.1),T (a.G z (normalPulse a p.2))⟫_ℂ := by
  rw [Reading.jump,normalPulse,normalPulse,map_smul,map_smul,map_smul,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,Complex.ofReal_inv,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_pow]
  unfold Reading.pulse
  ring

theorem earlier_jump_pair {T U : Op} (hr : 0 < r) (hR : 0 ≤ R)
    (hx : dist x p.1 ≤ R/240) (hy : dist x p.2 ≤ R/240)
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hT : EarlierOn x R (U-T) K)
    (hf : ∀ u, CompactInput (a.G z (normalPulse a u)) u r (C/a.S) δ)
    (hg : ∀ u, CompactInput (a.G z' (normalPulse a u)) u r (C/a.S) δ)
    (hc : ∀ u, dist x u ≤ R/240 →
      ‖a.G z' (normalPulse a u)-a.G z (normalPulse a u)‖ ≤ D/a.S) :
    ‖Reading.jump a z' U p - Reading.jump a z T p‖ ≤
      a.S*(2*C*D*‖U‖+C^2*earlierGain r R δ (U-T) K) := by
  let f (u) := a.G z (normalPulse a u)
  let g (u) := a.G z' (normalPulse a u)
  have he : ⟪g p.1,U (g p.2)⟫_ℂ - ⟪f p.1,T (f p.2)⟫_ℂ =
      ⟪g p.1-f p.1,U (g p.2)⟫_ℂ + ⟪f p.1,U (g p.2-f p.2)⟫_ℂ +
        ⟪f p.1,(U-T) (f p.2)⟫_ℂ := by
    rw [inner_sub_left,map_sub,inner_sub_right,ContinuousLinearMap.sub_apply,
      inner_sub_right]
    abel
  have ha := a.positive
  have hp := (norm_nonneg _).trans (hf p.1).1
  have hd := (norm_nonneg _).trans (hc _ hx)
  rw [earlier_jump_normal,earlier_jump_normal,← mul_sub, he,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hh := hT.compact hr hR hy hδ hK (hf p.2)
  have h₁ := (norm_inner_le_norm (𝕜 := ℂ) (g p.1-f p.1) (U (g p.2))).trans
    (mul_le_mul (hc _ hx) ((U.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hg p.2).1 (norm_nonneg _))) (norm_nonneg _) hd)
  have h₂ := (norm_inner_le_norm (𝕜 := ℂ) (f p.1) (U (g p.2-f p.2))).trans
    (mul_le_mul (hf p.1).1 ((U.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hc _ hy) (norm_nonneg _))) (norm_nonneg _) hp)
  have h₃ := (norm_inner_le_norm (𝕜 := ℂ) (f p.1) ((U-T) (f p.2))).trans
    (mul_le_mul (hf p.1).1 hh (norm_nonneg _) hp)
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) (by positivity : 0 ≤ a.S^3)).trans_eq ?_
  unfold earlierGain
  field_simp
  ring

end Critical.Shield.Method.Vary.Gauge.Board