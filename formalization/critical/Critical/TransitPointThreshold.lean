import Critical.TransitPointScale

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPointThresholdInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


structure Threshold (q : Plan β) (X A : ℝ) : Prop where
  lower : 8 ≤ allowanceAt A
  gap : 1/β ≤ allowanceAt A
  amp : 2*q.setup.M*q.setup.loss.K*A ≤ allowanceAt A
  short : leak ⌊A⌋₊ ≤ 1
  rem : leak ⌊A⌋₊ * Real.exp (X*A) ≤ prior A
  vector : ∀ {t : ℝ} (ht : 0 < t), t ≤ 1 → ∀ u : UnitTorus,
    ‖physicalHeatVector ht u‖ ≤ (allowanceAt A/32)*t⁻¹

theorem threshold (q : Plan β) (X : ℝ) : ∀ᶠ A in atTop, Threshold q X A := by
  obtain ⟨B,_,h⟩ := exists_physicalHeatVector_norm_le_inverse
  filter_upwards [fixed_allowance (2*q.setup.M*q.setup.loss.K),late_discount X,
    eventually_ge_atTop (8000:ℝ),eventually_ge_atTop (1000*(1/β)),
    eventually_ge_atTop (32000*B)] with a ha hd he hb hf
  have hh : a/1000+1 ≤ allowanceAt a := Real.add_one_le_exp _
  refine ⟨by linarith only [he,hh],by linarith only [hb,hh],ha,hd.2,hd.1,?_⟩
  intro t ht hs u
  exact (h ht hs u).trans (mul_le_mul_of_nonneg_right
    (by linarith only [hf,hh] : B ≤ allowanceAt a/32) (by positivity))

include p in
theorem face_le (hxy : x ≤ y) : i₀ ≤ j₀ :=
  s.grid.first_le (hxy.trans p.arc.2)

variable {X : ℝ}

theorem tariff (ht : Threshold q X A) (hx : -A/100 ≤ x) (hxy : x ≤ y) (hy : y ≤ 0) :
    Tariff (a₀) (b₀) (price s i₀ j₀) (leak ⌊A⌋₊) (allowanceAt A/(a₀).S) (allowanceAt A) := by
  have hs := (a₀).positive
  refine ⟨ht.lower,p.later r h hxy,?_,(p.start_price r h).trans ht.amp,
    price_nonneg _ _ _,ht.short,?_,?_,?_,ht.gap,r.transfer_domain h hx⟩
  · rw [p.contact_exp h,Real.exp_le_one_iff]
    linarith
  · unfold leak; positivity
  · exact (div_mul_cancel₀ _ hs.ne').le
  · exact div_nonneg (by linarith only [ht.lower]) hs.le

include r in
theorem late_warm (hxy : x ≤ y) : backtime s x ≤ (a₀).S/32 :=
  (r.backtime_start h).trans (div_le_div_of_nonneg_right (p.later r h hxy) (by norm_num))

theorem late_vector (ht : Threshold q X A) (hy : y ≤ 0) {τ : ℝ} (hτ : 0 < τ)
    (hu : τ ≤ (a₀).S/32) (ha : τ < (a₀).S/16) (u : UnitTorus) :
    ‖physicalHeatVector (L := 1) (sub_pos.mpr ha) u‖ ≤ allowanceAt A/(a₀).S := by
  have hh : (a₀).S ≤ 1 := by
    rw [p.contact_exp h,Real.exp_le_one_iff]
    linarith
  have hp := (a₀).positive
  refine (ht.vector (sub_pos.mpr ha) (by linarith only [hh,hτ]) _).trans ?_
  have h₁ : 0 ≤ allowanceAt A/32 := by linarith only [ht.lower]
  refine (mul_le_mul_of_nonneg_left (inv_anti₀ (show 0 < (a₀).S/32 by positivity)
    (show (a₀).S/32 ≤ (a₀).S/16-τ by linarith only [hu])) h₁).trans_eq ?_
  ring

end Gauge.Shot
end Critical.Shield.Method.Vary
