import PaperAlignment.PowerGradientCrude
import Critical.TangentSlotNearCool
import Critical.TangentThermalEnergySource
import Critical.AnnulusPowerBase
import Critical.AnnulusPowerColumns
import Critical.AnnulusFreeGradientSingles

/-! Eighth moments for solutions forced by the actual screened heat sources.
The K⁻¹ on the sides of the physical potential is retained. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedWeightFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000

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
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room


variable (h : s.Room w)
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}




open Spatial.Quartic

open Board Channel

open Local FreeSum Even Metric
local notation "Atom" => UnitTorus × UnitTorus


open Spatial.Fourth RealAxis.HeatSymbol
variable {k : ℕ} (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (x : UnitTorus)

def markedColumn := (a.base:ℂ) • a.G z (markedSource a x)

theorem marked_base : a.base ≤ a.S := by
  rw [a.base_eq]
  linarith only [Real.add_one_le_exp (-a.S)]

theorem marked_sixteen {r D Z:ℝ} (hr : 0 < r) (he : a.S = r^2) (hu : r ≤ 1)
    (hd : D ≤ Z^8) (ha : PowerArc16 a z D (heatConst+1)) :
    ScaledSixteenth (markedColumn a z x) x 0 r Z := by
  have hs := a.positive
  have hb := a.base_pos
  let f := markedSource a x
  have hh : a.S ≤ 1 := he.le.trans (pow_le_one₀ hr.le hu)
  have hc : ‖(a.S:ℂ) • (a.base:ℂ) • f‖ ≤ heatConst+1 := by
    have h₀ : ‖((a.S^2:ℝ):ℂ) • f‖ ≤ heatConst := heat_particle_bound a hh x
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),sq,mul_assoc] at h₀
    rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hs.le,
      Real.norm_of_nonneg hb.le]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (marked_base a) (norm_nonneg _)) hs.le).trans (h₀.trans (by linarith))
  have h₁ := ha _ hc
  rw [map_smul,map_smul,he] at h₁
  exact unscale16 hr hd h₁

theorem marked_radial (q : Plan β) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧
      ∀ {P : ProbabilityMeasure Ω} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
        {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
        {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
        {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
        Alarm.Thermal.Slender t → ∀ {κ : ℝ}, κ ≤ b → ∀ z x,
          ‖weightedColumn κ (Real.exp t) x (markedColumn (h.contact hl ht) z x)‖ ≤ C := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨D,η,hD,hη,hp⟩ := Alarm.Thermal.prepared_profile q.beta hc
  let b := η/16
  have hb : 0 < b := by unfold b; positivity
  have he : 8*b < η := by unfold b;linarith
  have hf := Alarm.Thermal.factor_pos he
  refine ⟨b/8,Alarm.Thermal.factor b η * D,by positivity,by positivity,?_⟩
  intro P W φ B A m s w h₀ l hl t ht hs κ hk z x
  let a := h₀.contact hl ht
  have hy : a.S = Real.exp t^2 := h₀.true_arc_time hl ht
  have heq : markedSource a x = Alarm.Thermal.plain (matrixHeat _ h₀.cube) t x := by
    rw [markedSource,RealAxis.HeatSymbol.screened_apply,←a.corr_eq]
    change Alarm.Thermal.plain (matrixHeat _ h₀.cube) (-(-t)) x = _
    rw [neg_neg]
  have h₁ : Alarm.Thermal.Profile (a.G z (markedSource a x)) x
      (Real.exp t) (D/radiusTime t) η := by
    rw [heq]
    exact hp hs h₀.cube (a.medium h₀.cube z rfl hy)
      (h₀.prior_prepared hl ht (Real.exp_pos _) hy z) x
  have hr := Real.exp_pos t
  have h₂ := (weightedColumn_reverse hr hs.1 hb.le (by linarith only [hk,hb] :
    3*κ ≤ 2*b/3) x _).trans (h₁.weighted hr hs.1 hb.le he)
  change ‖weightedColumn κ (Real.exp t) x (markedColumn a z x)‖ ≤ _
  rw [markedColumn,weightedColumn,map_smul,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg a.base_pos.le]
  refine (mul_le_mul (marked_base a) h₂ (norm_nonneg _) a.positive.le).trans_eq ?_
  rw [hy,radiusTime]
  field_simp

theorem marked_eighth (q : Plan β) :
    ∃ b : ℝ, 0 < b ∧ ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
      ∀ᶠ A in atTop, ∀ {P : ProbabilityMeasure Ω}
        {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
        {φ : UnitTorusMollifier} {B : ℝ} {m : Method q.setup}
        {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
        {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
        Alarm.Thermal.Slender t → ∀ {κ : ℝ}, κ ≤ b → ∀ z,
        PowerArc16 (h.contact hl ht) z (A^(inputPower θ 0)) (heatConst+1) →
        ∀ x, ScaledEighth (markedColumn (h.contact hl ht) z x) x (4*κ) (Real.exp t)
          (gradientSize A θ) := by
  obtain ⟨b,C,hb,hC,hw⟩ := marked_radial (Ω:=Ω) q
  refine ⟨b/64,by positivity,?_⟩
  intro θ hθ hu
  filter_upwards [input_allowance hθ hu 0 C,eventually_ge_atTop (1:ℝ)] with A ha hA
  intro P W φ B m s w h l hl t ht hs κ hk z hz x
  have hr := Real.exp_pos t
  have hd := le_self_pow₀ (Real.one_le_rpow hA (inputPower_pos hθ 0).le) (by decide : (8:ℕ) ≠ 0)
  have hx := marked_sixteen _ z x hr (h.true_arc_time hl ht) hs.1 hd hz
  have h₁ := hw h hl ht hs (show 14*(4*κ) ≤ b by linarith only [hk,hb]) z x
  have he := ScaledSixteenth.interpolate (u:=markedColumn (h.contact hl ht) z x) (x:=x)
    (C:=C) hr (le_refl (14*(4*κ))) ha.1 zero_lt_one
    (by simpa only [one_pow,mul_one] using hx)
    (by simpa only [mul_one] using h₁) ha.2.2.2.2
  simpa only [one_pow,mul_one] using he

end Room
end Gauge
end Critical.Shield.Method.Vary
