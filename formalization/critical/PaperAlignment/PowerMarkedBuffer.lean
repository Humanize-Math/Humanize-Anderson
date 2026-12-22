import PaperAlignment.PowerMarkedColumns
open Real

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedBufferFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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
local instance markedBufferSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance markedBufferBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel Local FreeSum Even Metric Shot
local notation "Atom" => UnitTorus × UnitTorus
variable {n k : ℕ} {a : Contact (ℕ → Ω) β} {κ r Y G : ℝ} {z : ℕ → Ω}

open Spatial.Fourth
open private local_price from Critical.AnnulusFreeCrudeJump
open private local_scale_eighth from Critical.AnnulusFreeCrudeColumns
variable {g Z C d₀ : ℝ}

theorem projected_seed_wide [NeZero n] (L : ℝ) (hk : 0 < κ) (hr : 0 < r)
    (hε : h.data.i.ε * φ.radius ≤ d₀*r) (x y : UnitTorus)
    (hd : L < dist x y) (d : Directions n) :
    weightedEnergy (-(4*κ)) r x (h.seedSheet (coord n) (beams n x (L/2) d)) ≤
      Real.exp (4*κ*d₀)*|w.2.1.2.1| * (‖d‖*Real.exp (2*κ*(dist x y/r))) := by
  have hd' : ‖coord n 0 (beams n x (L/2) d)‖ ≤ ‖d‖ := by
    refine ((coord n 0).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (coord_le _ _)).trans ?_)
    exact ((beams n x (L/2)).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (beam_norm _ _ _))
  have hc : Real.exp (4*κ*((h.data.i.ε * φ.radius + L/2)/r)) ≤
      Real.exp (4*κ*d₀)*Real.exp (2*κ*(dist x y/r)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    rw [add_div,show L/2/r = L/r/2 by ring]
    have h₀ := (div_le_iff₀ hr).mpr hε
    have h₁ := div_le_div_of_nonneg_right hd.le hr.le
    nlinarith only [mul_le_mul_of_nonneg_left h₀ hk.le,mul_le_mul_of_nonneg_left h₁ hk.le]
  refine (bill_supported (by positivity : 0 ≤ 4*κ) hr x _
    (fun z hz => h.centre_support x z d (L/2) hz)).trans ?_
  refine (mul_le_mul hc ((h.seedSheet_energy (coord n) _).trans
    (mul_le_mul_of_nonneg_left hd' (abs_nonneg _))) (Spatial.Gate.energy_nn _) (by positivity)).trans_eq ?_
  ring

theorem package_ready_wide [NeZero n] (hj : k ≤ s.grid.k) (hk : 0 < κ) (hr : 0 < r)
    (hε : h.data.i.ε * φ.radius ≤ d₀*r) (hd₀ : 0 ≤ d₀) (hG : 0 ≤ G)
    (ha : h.EnergyBound (coord n) k G z) (hl : h.beamLedger n k z κ r G L) :
    h.PerturbationBounds (coord n) k z κ r (Real.exp (4*κ*d₀)*|w.2.1.2.1|)
      (q.setup.M*G) (fun c d => beams n c (L/2) d) L := by
  refine ⟨fun d => ?_,fun d i hi => h.layer_energy (coord n) hj ha d i hi,?_⟩
  · have hh := Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 4*κ*d₀)
    exact mul_le_mul (le_mul_of_one_le_left (abs_nonneg _) hh)
      (((coord n 0).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (coord_le _ _)))
      (norm_nonneg _) (by positivity)
  intro c e he d
  refine ⟨h.projected_seed_wide L hk hr hε c e he d,?_⟩
  intro i hi
  have ht := s.grid.pos (i+1)
  have hc : Real.exp (2*κ*(L/r)) ≤ Real.exp (2*κ*(dist c e/r)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right he.le hr.le) (by positivity))
  refine (mul_le_mul_of_nonneg_left ((h.beam_energy hj hl c d i hi).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) (norm_nonneg _)))
    (div_nonneg q.setup.nonneg ht.le)).trans_eq ?_
  field_simp
  ring

def columnAllowanceWide (s : Setup β) (hk : 0 < κ) (C G Z d₀ : ℝ) :=
  4 * scaledColumnPrice s (mul_pos (by norm_num : (0:ℝ) < 4) hk) C
    (Real.exp (4*κ*d₀)) (s.M*G) * Z

theorem dimension_fee_wide (S : Setup β) (hk : 0 < κ) (hr : 0 < r)
    (hu : r ≤ 1/2) (ha : a.S = r^2) (hZ : 0 ≤ Z) (hg : 0 ≤ g)
    (hC : 0 ≤ C) (hY : 0 ≤ Y) (hp : columnAllowanceWide S hk C G Z d₀ ≤ Y) :
    let hk' := mul_pos (by norm_num : (0:ℝ) < 4) hk
    (a.base^2)⁻¹ *
      packageCost S hk' r C (smoothingMoment (4*κ) r Z) (baseMoment hk' r Z)
        (Real.exp (4*κ*d₀)*|g|) (S.M*(g*G)) ≤ g*Y/r^6 := by
  intro hk'
  have hu' : a.S ≤ 1 := ha.trans_le (by nlinarith only [hu,hr])
  have hs : r^2 ≤ 2*a.base := ha.ge.trans (Tangent.Reading.base_lower a hu')
  have hs' : r^4 ≤ 4*a.base^2 := by
    refine le_trans (le_of_eq (show r^4 = (r^2)^2 by ring))
      ((pow_le_pow_left₀ (sq_nonneg _) hs 2).trans_eq ?_)
    ring
  have ha' := a.base_pos
  rw [scaled_column_fee S hk' hr hZ hC,abs_of_nonneg hg]
  have he : scaledColumnPrice S hk' C (Real.exp (4*κ*d₀)*g) (S.M*(g*G)) * Z ≤
      g*Y/4 := by
    have hh := mul_le_mul_of_nonneg_left hp hg
    unfold columnAllowanceWide scaledColumnPrice at *
    linarith only [hh]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he (sq_nonneg _))
    (by positivity : 0 ≤ (a.base^2)⁻¹)).trans ?_
  have h : r^6 ≤ a.base^2*(4*r^2) := by
    linarith only [mul_le_mul_of_nonneg_right hs' (sq_nonneg r)]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left (mul_nonneg hg hY) (by positivity) h)
  field_simp

theorem gradient_allowance_wide (S : Setup β) {κ : ℝ} (hk : 0 < κ) (C d₀ : ℝ) :
    ∀ᶠ D in atTop, columnAllowanceWide S hk C D D d₀ ≤ D^3 := by
  let hk' := mul_pos (by norm_num : (0:ℝ) < 4) hk
  let c₀ := 4 * (Real.exp (4*κ*d₀) * Real.sqrt (Real.sqrt (baseVolume hk')))
  let c₁ := 4 * S.M * (Real.sqrt (Real.sqrt (densityPrice hk' C)) *
      Real.exp (3*(2*(4*κ)))^2 * radiusPrice S)
  filter_upwards [eventually_ge_atTop (c₀+c₁),eventually_ge_atTop (1:ℝ)] with D he hd
  have hc : 0 ≤ c₀ := by unfold c₀; positivity
  calc
    _ = c₀ * D + c₁ * D^2 := by unfold c₀ c₁ columnAllowanceWide scaledColumnPrice; ring
    _ ≤ c₀ * D^2 + c₁ * D^2 := add_le_add
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hd (by decide)) hc) le_rfl
    _ = (c₀+c₁) * D^2 := by ring
    _ ≤ D * D^2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ = D^3 := by ring

theorem MarkedColumns.wide_charges [NeZero n] (hz : h.MarkedColumns n k z a κ r C G)
    (hj : k ≤ s.grid.k) (hr : 0 < r) (hu : r ≤ 1/2) (ha : a.S = r^2)
    (hs : Real.sqrt (s.grid.t k) ≤ 2*r) (hε : h.data.i.ε * φ.radius ≤ d₀*r)
    (hk : 0 < κ) (hg : 0 ≤ w.2.1.2.1) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hd₀ : 0 ≤ d₀) (hp : columnAllowanceWide q.setup (by positivity : 0 < κ/8) C G G d₀ ≤ G^3) :
    Nonempty (h.MarkedCharges (coord n) k z a
      (κ/8) r (w.2.1.2.1*G^3/r^6) (fun x u => beams n x (2*r) u) (4*r)) := by
  obtain ⟨⟨d,hd,hd',ht⟩,hE,hL,hcol⟩ := hz
  have hk' : 0 < κ/8 := by positivity
  have h₁ := h.package_ready_wide hj hk' hr hε hd₀ (mul_nonneg hg hG) hE hL
  have h₂ := dimension_fee_wide q.setup hk' hr hu ha hG hg hC (pow_nonneg hG 3) hp
  have h₃ := h.heated_marked (coord n) hj hr hu hd hd' hC hs ht hk'
    (mul_nonneg q.setup.nonneg (mul_nonneg hg hG))
    (fun x => (local_scale_eighth (hcol x) hr
      (show 4*(κ/8) ≤ 4*κ by linarith only [hk])).heat hj hr hs (by positivity)) h₁ h₂
  rw [show 4*r/2 = 2*r by ring] at h₃
  exact h₃

end Room
end Gauge
end Critical.Shield.Method.Vary

