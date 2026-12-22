import Critical.TransitHeatArcPrice
import Critical.TransitHeatBilinear

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatFarCostInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
namespace Backheat
open Finset


variable {Y : Type} [MeasurableSpace Y] {δ : ℝ} (a b : Contact Y δ) (z : Y)
    {τ M E F R H : ℝ} {hτ : 0 < τ}


theorem far_bilinear (he : a.b.ref.D = b.b.ref.D) {x : UnitTorus × UnitTorus}
    (hR : 0 < R)
    (hu : Tight hτ x.1 R M E (returned a b z (pulse a x.1)))
    (hv : Tight hτ x.2 R M E (returned a b z (pulse a x.2)))
    (v : State) (V U : UnitTorusOperator) (hV : ‖⟪a.G z (pulse a x.1),(V-U) (a.G z (pulse a x.2))⟫_ℂ‖ ≤ H) :
    let T := sandwich b z v U
    let L := localEnergy hτ (T * leg (x.2-x.1)) x.1 R
    reading a (sandwich a z v V) x ≤
      a.S/a.base^2*(b.base^2*(Real.sqrt L*M^2 + ‖T‖*(E*(2*M+E)))+H) := by
  intro T L
  have hr := congrArg norm (restart a b z he v V U (pulse a x.1) (pulse a x.2))
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hr
  have hp := sq_pos_of_pos a.base_pos
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (hr.le.trans ((norm_sub_le _ _).trans (add_le_add ?_ ?_))) (div_nonneg a.positive.le hp.le))
  · unfold reading
    rw [← mul_assoc,div_mul_cancel₀ _ hp.ne']
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hu.rectangle hv hR T) (sq_nonneg _)
  · exact hV

private theorem layer_norm {X u F δ L T E G Z : ℝ} (hu : 0 < u)
    (hx : 8 ≤ X) (hl : 0 ≤ L) (ht : 0 ≤ T) (he₀ : 0 ≤ E) (he : E ≤ 1) (hz : 0 ≤ Z)
    (hf₀ : 0 ≤ F) (hf : F ≤ X) (hd₀ : 0 ≤ δ) (hd : δ ≤ E)
    (_hg₀ : 0 ≤ G) (hg : G ≤ 2*Z) :
    4/u * (u^2*(L*(X^3)^2+T*(E*(2*X^3+E)))+
      G*(u*δ*(2*(u*F)+u*δ))) ≤
        4*(u*(X^7*(L+E*(T+Z)))) := by
  have h₀ : 1 ≤ X := by linarith
  have h₁ : 0 ≤ X := zero_le_one.trans h₀
  have h₂ : (X^3)^2 ≤ X^7 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ h₀ (by decide)
  have h₃ : 2*X^3+E ≤ X^7 := by
    have hu := pow_le_pow_right₀ h₀ (by decide : 4 ≤ 7)
    have hv := one_le_pow₀ (n := 3) h₀
    linarith only [hu,hv,he,mul_le_mul_of_nonneg_right hx (pow_nonneg h₁ 3)]
  have h₄ : 2*(2*F+δ) ≤ X^7 := by
    linarith only [pow_le_pow_right₀ h₀ (by decide : 2 ≤ 7),hd,he,hf,hx,
      mul_le_mul_of_nonneg_right hx h₁]
  have h₅ : G*(δ*(2*F+δ)) ≤ Z*(E*X^7) := by
    have hh := mul_le_mul hg hd hd₀ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ 2*F+δ by positivity),
      mul_le_mul_of_nonneg_right h₄ (mul_nonneg hz he₀)]
  rw [div_mul_eq_mul_div,div_le_iff₀ hu]
  linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ u^2*L by positivity),
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ u^2*T*E by positivity),
    mul_le_mul_of_nonneg_left h₅ (sq_nonneg u)]

theorem far_bound (a b : Contact Y β) {X η C ε U Z H T : ℝ} {d : ℕ} (e : Envelope m A d K η C ε X)
    (hs : a.S ≤ 1) (ho : b.S ≤ a.S) (hz : 0 ≤ Z) (hh : 0 ≤ H) (ht : 0 ≤ T)
    (hv : U ≤ 2*Z) (hV : 0 ≤ U) :
    let F := columnSize a C
    let Δ := a.S*Real.sqrt (ε/(10*q.setup.δ))
    let E := Real.exp (-η*A)
    a.S/a.base^2*(b.base^2*(H*(X^3)^2+T*(E*(2*X^3+E)))+
      U*(Δ*(2*F+Δ))) ≤
      4*(a.S*(X^7*(H+E*(T+Z)))) := by
  intro F Δ E
  have hf : F = a.S*(C/β) := by unfold F columnSize; ring
  have ha := a.positive
  have hC := div_nonneg e.preimage q.beta.le
  have hX : 0 ≤ X := by linarith only [e.large]
  have hb := (Tariff.right b).trans (pow_le_pow_left₀ b.positive.le ho _)
  rw [hf]
  unfold Δ E
  refine (mul_le_mul_of_nonneg_right (price_at_contact a hs) (by positivity)).trans ?_
  refine le_trans ?_ (layer_norm ha e.large hh ht (Real.exp_pos _).le e.decay hz hC
    e.column (Real.sqrt_nonneg _) e.boundary hV hv)
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hb
    (by positivity)) le_rfl) (by positivity)

end Backheat
end Gauge.Shot
end Critical.Shield.Method.Vary
