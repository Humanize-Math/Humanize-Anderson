import Critical.TangentSlotPulseLegs
import Critical.TangentSweepChilled

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepPulseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2400000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
namespace Room
open Shot Shot.Backheat



open RealAxis.HeatSymbol
local notation "H" => UnitTorusL2

/-- Earlier levels are silent inside the ball only until the inserted
filters have a common heat preimage. -/
theorem sweep_legs (q : Plan β) :
    ∃ D κ γ : ℝ, 0 < D ∧ 0 < κ ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {i j : ℕ} (hi : i ≤ j) (hj : j ≤ s.grid.k)
      {u t : ℝ} (hu : u ∈ s.grid.arc i) (ht : t ∈ s.grid.arc j),
      2 ≤ A → Alarm.Thermal.Slender t → A^2*Real.exp t ≤ 1 →
      let b := h.contact (hi.trans hj) hu
      let a := h.contact hj ht
      ∀ {l c : ℝ}, 0 < c → radiusTime l ≤ a.S → 4*b.S ≤ radiusTime l →
      radiusTime l ≤ 2*c → a.S^2 ≤ 2*radiusTime l*c → ∀ (z : ℕ → Ω) (x : UnitTorus),
      h.Vacant z x (A^2*Real.exp t) (2*(b.S/16)) i j →
      ∃ g, Board.LocalLeg (warm_pos b.positive) g x (A^2*Real.exp t) κ (D*A/b.S^2) ∧
        ‖returned a b z (Alarm.Thermal.warmPulse l c x)-g‖ ≤ D*A/b.S^2*Real.exp (-(γ*A^2)) := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨C,δ,hC,hδ,hf⟩ := Alarm.sweep_shell q.beta hc
  obtain ⟨F,η,hF,hη,hw⟩ := Shot.sweepChilled_price q.beta hc
  let L := |q.setup.loss.K*q.setup.M|
  let κ := η/12
  let γ := min δ (1/12800)
  have hk : 0 < κ := by unfold κ; positivity
  have hg : 0 < γ := by unfold γ; positivity
  have hl : 0 ≤ L := abs_nonneg _
  let D := 1 + Real.exp κ*F + Real.exp (17*κ)*(2*L*C) + 17*L*C
  refine ⟨D,κ,γ,by unfold D; positivity,hk,hg,?_⟩
  intro Ω _ P W φ B A m s w h i j hi hj u t hu ht ha hs hR b a l c hc hl hb hlt ha₀ z x hv
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos _
  have hn : 0 < A := s.pos
  have hy : a.S = r^2 := by change time (-t) = r^2;rw [time,neg_neg]
  have hw₀ : Real.exp l ≤ r := le_of_sq_le_sq (hl.trans_eq hy) hr.le
  have hc' : r^4 ≤ 2*(Real.exp l)^2*c := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,←hy]
    exact ha₀
  have hp := b.positive
  have h₀ : b.S ≤ r^2 := (show b.S ≤ 4*b.S by linarith only [hp]).trans (hb.trans (hl.trans_eq hy))
  have h₁ : r ≤ A^2*r := le_mul_of_one_le_left hr.le (one_le_pow₀ (by linarith only [ha]))
  let p := a.medium h.cube z rfl hy
  have h₂ : Decay.Prepared p.U r heatCost := h.prior_prepared hj ht hr hy z
  have hz : ‖a.G z (Alarm.Thermal.warmPulse l c x)‖ ≤ C*r⁻¹^2 ∧
      ∃ v : UnitTorusDomain, Screen.Supported v (testing (A^2*r) x) ∧
      ‖a.G z (Alarm.Thermal.warmPulse l c x) - (v:H)‖ ≤ C*r⁻¹^2*Real.exp (-(δ*A^2)) := by
    have hz' := (hf hr hs.1 hs.2 (Real.exp_pos _) hw₀
      (show 0 < radiusTime l/16 by unfold radiusTime; positivity) rfl h.cube p h₂ hc hc' x).2
    exact ⟨hz'.1,hz'.2 (A^2) (sq_nonneg _)⟩
  obtain ⟨hd,v,hs',he⟩ := hz
  have h₃ : Real.exp (-(δ*A^2)) ≤ Real.exp (-(γ*A^2)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
  have htight := h.patch_source hi hj hu ht ha z x hv hC.le hg.le (min_le_right _ _) h₀
    (a.G z (Alarm.Thermal.warmPulse l c x)) hd hs' (he.trans (mul_le_mul_of_nonneg_left h₃ (by positivity)))
  obtain ⟨g,hg₁,hg₂⟩ := Board.tight_local htight (by positivity) hR hk.le
  have hf' : Board.LocalLeg (warm_pos b.positive) (sweepChilled a b l c x z) x r η (F/b.S^2) := by
    have hh : Alarm.Thermal.Slender (-a.s) := by
      change Alarm.Thermal.Slender (-(-t)); rwa [neg_neg]
    have hh' : Real.exp (-a.s) = r := by change Real.exp (-(-t)) = _;rw [neg_neg]
    rw [←hh']
    exact hw a b h.cube rfl rfl hh hc hl hb hlt ha₀ z (h.prior_prepared hj ht (Real.exp_pos _) rfl z) x
  refine ⟨sweepChilled a b l c x z - g,((hf'.enlarge hr h₁ hR hη.le).sub hg₁).increase ?_,?_⟩
  · have hd' : Real.exp κ*F + Real.exp (17*κ)*(2*L*C)*A ≤ D*A := by
      have hh : 1 ≤ A := by linarith only [ha]
      have h₄ : Real.exp κ*F ≤ Real.exp κ*F*A := le_mul_of_one_le_right (by positivity) hh
      unfold D
      linarith only [h₄,hn,show 0 ≤ 17*L*C*A by positivity]
    exact le_trans (le_of_eq (by unfold κ L; ring)) (div_le_div_of_nonneg_right hd' (sq_nonneg b.S))
  · rw [returned_sweepChilled,sub_sub_sub_cancel_left,norm_sub_rev]
    have h₄ : 17*L*C ≤ D := le_add_of_nonneg_left (by positivity)
    exact hg₂.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₄ hn.le) (sq_nonneg _))
      (Real.exp_pos _).le)

end Room
end Gauge
end Critical.Shield.Method.Vary
