import PaperAlignment.FixedSector

/-! Charges and differences of one cell at every admissible measurement. -/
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

open Strip Alarm.OffBall
local notation "m₀" => refSum (radiusTime y) (kinetic x₀) (0:Grid 4)
variable {n : ℕ}

theorem ref_contact_apply (u : Cubes n) (z : ℕ → Ω) :
    p.ref_slot h (x₀:=x₀) u z = m₀^2 * (τ₀*(⟪unitVector,R₀ z
      (Strip.normalized (Real.sqrt τ₀) u)⟫_ℂ).re) := by
  have hp := (c₀).positive
  have he : probe u = τ₀ • Strip.normalized (Real.sqrt τ₀) u := by
    rw [Strip.normalized,Real.sq_sqrt hp.le,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  rw [ref_slot,he,← Complex.coe_smul,map_smul,inner_smul_right,Complex.re_ofReal_mul]



theorem ref_slot_bound (hj : g.grid.firstFace y < g.grid.k)
    {U : ℝ} (hu : 0 ≤ U) (hu' : U ≤ τ₀) (hr : RefRitz g h p hx₀ U)
    (hn : 0 < n) (hq : 1/(n:ℝ) ≤ Real.sqrt τ₀) (u : Cubes n) (z : ℕ → Ω) :
    |p.ref_slot (x₀:=x₀) h u z| ≤ (195^2*slotConst (β/2))*A^4*(c₀).S := by
  have hs := (c₀).positive
  have ht := h.shot_unit hj p.arc
  have ht' : t₀ ≤ 1 := by rw [← p.scan_time h]; exact ht
  have hv := p.ref_cell_local h hx₀ hj hu hu' hr z (unitCoarseGridCentre n u) _
    (normalized_size (Real.sqrt_pos.mpr hs) hn hq u)
    (normalized_weight (Real.sqrt_pos.mpr hs) (Real.sqrt_le_one.mpr ht) hn hq u)
  have he : |m₀| ≤ 195/(c₀).S := by
    rw [p.scan_time h]
    exact ref_symbol hx₀ ht' (k:=0) (Or.inl rfl)
  rw [p.ref_contact_apply h (x₀:=x₀),abs_mul,abs_pow,abs_mul,abs_of_pos hs]
  apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) he 2)
    (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hv) hs.le)
    (by positivity) (sq_nonneg _)).trans_eq
  field_simp
  ring

theorem ref_slot_difference (hj : g.grid.firstFace y < g.grid.k)
    {U : ℝ} (hu : 0 ≤ U) (hr : RefRitz g h p hx₀ U)
    (hn : 0 < n) (hq : 1/(n:ℝ) ≤ Real.sqrt τ₀) (u : Cubes n) (z z' : ℕ → Ω)
    (hh : ∀ a, ∀ b ∈ testing (h.slotWidth hj p.arc) (unitCoarseGridCentre n u),
       (m.data W φ h.data.i g.grid j₀ (restore W z) a b).re =
       (m.data W φ h.data.i g.grid j₀ (restore W z') a b).re) :
    |p.ref_slot (x₀:=x₀) h u z - p.ref_slot (x₀:=x₀) h u z'| ≤ 195^2*3*U := by
  have hs := (c₀).positive
  have ht := h.shot_unit hj p.arc
  have ht' : t₀ ≤ 1 := by rw [← p.scan_time h]; exact ht
  have hv := p.ref_stable h hx₀ hj z hu hr (unitCoarseGridCentre n u) _
    (normalized_weight (Real.sqrt_pos.mpr hs) (Real.sqrt_le_one.mpr ht) hn hq u) z' hh
  have he : |m₀| ≤ 195/(c₀).S := by
    rw [p.scan_time h]
    exact ref_symbol hx₀ ht' (k:=0) (Or.inl rfl)
  rw [p.ref_contact_apply h (x₀:=x₀),p.ref_contact_apply h (x₀:=x₀),← mul_sub,← mul_sub,← Complex.sub_re,← inner_sub_right,
    abs_mul,abs_pow,abs_mul,abs_of_pos hs]
  apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) he 2)
    (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ((unit_inner _).trans hv)) hs.le)
    (by positivity) (sq_nonneg _)).trans_eq
  field_simp
  ring


end Shot
end Gauge
end Critical.Shield.Method.Vary
