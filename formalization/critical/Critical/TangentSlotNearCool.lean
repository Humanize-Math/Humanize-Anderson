import Critical.TangentSlotNearGreen
import Critical.TangentSlotNearShift

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearCoolInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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



open Alarm.Thermal
private theorem local_time {s t : ℝ} {hs : 0 < s} {ht : 0 < t} {f : H}
    {x : UnitTorus} {r κ D : ℝ} (he : s = t) (h : Board.LocalLeg hs f x r κ D) :
    Board.LocalLeg ht f x r κ D := by
  cases he
  exact h

/-- Removing the earlier heat from the free returned columns preserves
exponential localization of their difference. -/
theorem twin_cooled (q : Plan β) :
    ∃ C κ γ : ℝ, 0 ≤ C ∧ 0 < κ ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {i l : ℕ} (hi : i ≤ s.grid.k) (hl : l ≤ s.grid.k)
      {u t : ℝ} (hu : u ∈ s.grid.arc i) (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t →
      ∀ {x y : UnitTorus} {R : ℝ}, 0 ≤ R → dist x y ≤ R/240 →
      ∀ {z z' : ℕ → Ω},
      (∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
        s.potentialAt l w z (v:H) = s.potentialAt l w z' (v:H)) →
      let a := h.contact hl ht
      let b := h.contact hi hu
      4*b.S ≤ a.S →
      Board.LocalLeg (warm_pos b.positive) (cooled a b y z - cooled a b y z')
        y (Real.exp t) κ (C*Real.exp (-(γ*(R/Real.exp t)))/b.S^2) := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨C,γ,hC,hγ,hf⟩ := twin_columns q
  obtain ⟨D,η,hD,hη,hp⟩ := prepared_profile q.beta hc
  obtain ⟨T,κ,hT,hκ,hk⟩ := shifted_free (half_pos hη)
  refine ⟨T*(2*D+C),κ,γ/2,by positivity,hκ,by positivity,?_⟩
  intro Ω _ P W φ B A m s w h i l hi hl u t hu ht hs x y R hR hx z z' he a b hba
  have hy : a.S = Real.exp t^2 := by change time (-t) = _;rw [time,neg_neg]
  have hb : b.S = Real.exp u^2 := by change time (-u) = _;rw [time,neg_neg]
  let E := Real.exp (-(γ/2*(R/Real.exp t)))
  have he' : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  let v (z : ℕ → Ω) := a.G z (markedSource a y)
  have heq : markedSource a y = Alarm.Thermal.plain (matrixHeat _ h.cube) t y := by
    rw [markedSource,RealAxis.HeatSymbol.screened_apply,←a.corr_eq]
    change Alarm.Thermal.plain (matrixHeat _ h.cube) (-(-t)) y = _
    rw [neg_neg]
  have h₁ (z : ℕ → Ω) : Alarm.Thermal.Profile (v z) y (Real.exp t) (D/radiusTime t) η := by
    unfold v
    rw [heq]
    exact hp hs h.cube (a.medium h.cube z rfl hy)
      (h.prior_prepared hl ht (Real.exp_pos _) hy z) y
  have h₂ : ‖v z - v z'‖ ≤ C/radiusTime t * E^2 := by
    refine (hf h hl ht hs hR hx he).trans_eq ?_
    unfold E
    rw [sq (Real.exp (-(γ/2*(R/Real.exp t)))),←Real.exp_add,
      show -(γ/2*(R/Real.exp t)) + -(γ/2*(R/Real.exp t)) = -(γ*(R/Real.exp t)) by ring,
      inv_pow,div_eq_mul_inv C]
    rfl
  have hh := (h₁ z).twin_sub (h₁ z') (Real.exp_pos _).le he'
    (div_nonneg hC.le (by unfold radiusTime;positivity)) h₂
  rw [show (2*(D/radiusTime t)+C/radiusTime t)*E = (2*D+C)*E/radiusTime t by ring] at hh
  have hh' : 4*radiusTime u ≤ radiusTime t := by rw [hy,hb] at hba; exact hba
  have h₃ := hk hs hh' h.cube hh
  rw [←mul_assoc T] at h₃
  rw [cooled_eq a b rfl,cooled_eq a b rfl,
    show -a.s = t from neg_neg _,show -b.s = u from neg_neg _]
  have h₄ : radiusTime u = b.S := by rw [hb];rfl
  have hp' : 0 < b.S/16 := warm_pos b.positive
  have he' := local_time (ht := hp') (congrArg (· / 16) h₄) h₃
  rw [h₄] at he'
  exact he'
end Room
end Gauge
end Critical.Shield.Method.Vary
