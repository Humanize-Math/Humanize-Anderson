import PaperAlignment.FixedResponse
import Critical.TransitArcIsoOrder

/-! Spatial decomposition of the centered zero-mode reading at a fixed matrix. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot y) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}

open Backheat
local notation "j₀" => g.grid.firstFace y
local notation "G₀" => matrixHeat (G x₀) (cube x₀ (And.left hx₀))
local notation "τ₀" => Contact.S (h.contact p.bound p.arc)
local notation "R₀" => reaction (Contact.b (h.contact p.bound p.arc)) t₀ (kinetic x₀)

open Tangent Strip Alarm.OffBall
local notation "m₀" => refSum (radiusTime y) (kinetic x₀) (0:Grid 4)
variable {n : ℕ}


def refFluctuation (x₀ : State) (w : Input) (z : ℕ → Ω) :=
  p.atMatrix x₀ 0 w z - ∫ b, p.atMatrix x₀ 0 w b ∂ν₀

def ref_slot (u : Cubes n) (z : ℕ → Ω) :=
  m₀^2 * (⟪unitVector,R₀ z (probe u)⟫_ℂ).re

include hx₀ in
theorem ref_slot_measurable (u : Cubes n) : Measurable (p.ref_slot h (x₀:=x₀) u) := by
  have hg := (p.secure_read h hx₀).measurable
  have hm := Complex.continuous_re.measurable.comp
    ((innerSL ℂ unitVector).measurable.comp (hg.apply_continuousLinearMap (probe u)))
  exact measurable_const.mul hm

theorem ref_slot_sum (hn : 0 < n) (z : ℕ → Ω) :
    p.atMatrix x₀ 0 w z = (∑ u : Cubes n, p.ref_slot h (x₀:=x₀) u z) - m₀ := by
  rw [p.atMatrix_eq h,ordinary,Meter.diagonal,Meter.entry]
  simp only [ref_slot,← Finset.mul_sum,← Complex.re_sum,← inner_sum,← map_sum,probe_sum hn]

include hx₀ in
theorem ref_slot_center (hn : 0 < n) {H : ℝ} (hb : ∀ (u : Cubes n) (z), |p.ref_slot h (x₀:=x₀) u z| ≤ H)
    (z : ℕ → Ω) :
    p.refFluctuation x₀ w z =
      ∑ u : Cubes n, (p.ref_slot h (x₀:=x₀) u z - ∫ b, p.ref_slot h (x₀:=x₀) u b ∂ν₀) := by
  have hi (u : Cubes n) : Integrable (p.ref_slot h (x₀:=x₀) u) ν₀ :=
    (integrable_const H).mono' (p.ref_slot_measurable h hx₀ u).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb u x))
  have hs : Integrable (fun z => ∑ u : Cubes n, p.ref_slot h (x₀:=x₀) u z) ν₀ :=
    integrable_finset_sum _ (fun u _ => hi u)
  rw [refFluctuation,show p.atMatrix x₀ 0 w =
    fun z => (∑ u : Cubes n, p.ref_slot h (x₀:=x₀) u z) - m₀ from funext (p.ref_slot_sum h (x₀:=x₀) hn)]
  rw [integral_sub hs (integrable_const _),integral_finset_sum _ (fun u _ => hi u),
    integral_const,Finset.sum_sub_distrib]
  simp

theorem ref_slot_apply (u : Cubes n) (z : ℕ → Ω) :
    p.ref_slot h (x₀:=x₀) u z = m₀^2 * (t₀*(⟪unitVector,R₀ z
      (Strip.normalized (Real.sqrt t₀) u)⟫_ℂ).re) := by
  have hp := Mass.pos y
  have he : probe u = t₀ • Strip.normalized (Real.sqrt t₀) u := by
    rw [Strip.normalized,Real.sq_sqrt hp.le,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  rw [ref_slot,he,← Complex.coe_smul,map_smul,inner_smul_right,Complex.re_ofReal_mul]

include h hx₀ in
theorem ref_range (ht : t₀ ≤ 1) (z : ℕ → Ω) :
    |p.atMatrix x₀ 0 w z| ≤ (195^2/(β/2)+195)/t₀ := by
  have he := Mass.pos y
  have hv := ref_symbol hx₀ ht (k:=0) (Or.inl rfl)
  have hu : 0 ≤ 2*(t₀/β) := by have := q.beta; positivity
  refine (p.atMatrix_bound h hx₀ 0 z).trans ?_
  rw [← sq_abs]
  exact (add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hv _) hu)
    hv).trans_eq (by have hb := q.beta; field_simp; ring)

include h hx₀ in
theorem ref_center_range (ht : t₀ ≤ 1) (z : ℕ → Ω) :
    |p.refFluctuation x₀ w z| ≤ meanPrice (β/2)/t₀ := by
  have hh : |∫ z, p.atMatrix x₀ 0 w z ∂ν₀| ≤ (195^2/(β/2)+195)/t₀ := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall (fun u => ?_) :
        ∀ᵐ u ∂ν₀, ‖p.atMatrix x₀ 0 w u‖ ≤ (195^2/(β/2)+195)/t₀)).trans_eq (by simp)
    rw [Real.norm_eq_abs]
    exact p.ref_range h hx₀ ht u
  exact (abs_sub ..).trans ((add_le_add (p.ref_range h hx₀ ht z) hh).trans_eq
    (by unfold meanPrice; ring))


end Shot
end Gauge
end Critical.Shield.Method.Vary
