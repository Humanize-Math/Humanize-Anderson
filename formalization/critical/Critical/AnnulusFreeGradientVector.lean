import Critical.AnnulusFreeGradientOpPrice
import Critical.AnnulusFreeGradientShiftedEnergy
import Critical.AnnulusFreeGradientScaled

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradVectorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {z z' : ℕ → Ω}
set_option Elab.async false
variable {k J : ℕ} {C F q₀ ρ I T : ℝ}
open Spatial.Gate

open Spatial.Fourth Tangent.FreeSum
variable {κ r a : ℝ} {i : ℕ}
local notation "τ" => s.grid.t (j+1)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₁" => Real.sqrt (τ)

open Shot
local notation "r₀" => Real.sqrt (σ₀)
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

variable {Z b : ℝ} {hj : j < s.grid.k} {l : Fin (m.probes (r₁)).m} {x : UnitTorus}
def probeUnit (hk : 0 < κ) (C Z : ℝ) :=
  Real.sqrt (Real.sqrt (densityPrice hk C))*Real.exp (3*(2*κ))^2*Z
theorem probeUnit_nonneg (hk : 0 < κ) (hZ : 0 ≤ Z) (C : ℝ) :
    0 ≤ probeUnit hk C Z := by unfold probeUnit; positivity

theorem point_factor (hi : i < j) (hk : 0 < κ) (hb : 1 ≤ b) (hC : 0 ≤ C) (hz : 0 ≤ Z) :
    Real.sqrt (sparsePrice s (j+1) hk (r₁) b C
      (smoothingMoment κ (r₁) (Z*(r₁)^4)) i) / τ =
      probeUnit hk C Z * (scaleFraction s i j + 1/b) := by
  have ht := s.grid.pos (j+1)
  have he := Real.sqrt_pos.mpr ht
  have hd := densityPrice_nonneg hk hC
  have hh : Real.sqrt (Real.exp (3*(2*κ))^8) = Real.exp (3*(2*κ))^4 := by
    rw [show Real.exp (3*(2*κ))^8 = (Real.exp (3*(2*κ))^4)^2 by ring,Real.sqrt_sq (by positivity)]
  have hs : Real.sqrt (Real.exp (3*(2*κ))^4) = Real.exp (3*(2*κ))^2 := by
    rw [show Real.exp (3*(2*κ))^4 = (Real.exp (3*(2*κ))^2)^2 by ring,Real.sqrt_sq (by positivity)]
  have hp : Real.sqrt ((Z*(r₁))^4) = (Z*(r₁))^2 := by
    rw [show (Z*(r₁))^4 = ((Z*(r₁))^2)^2 by ring,Real.sqrt_sq (by positivity)]
  rw [sqrt_sparsePrice hk he hb hC,visibleRadius,if_pos (Nat.succ_lt_succ hi)]
  unfold smoothingMoment probeUnit scaleFraction diameterAt
  rw [show Z*(r₁)^4/(r₁)^3 = Z*(r₁) by field_simp; ring,
    Real.sqrt_mul (show 0 ≤ Real.exp (3*(2*κ))^8 by positivity),hh,hp,
    Real.sqrt_mul (Real.sqrt_nonneg _),Real.sqrt_mul (by positivity),hs,Real.sqrt_sq (by positivity)]
  have hb' : 0 < b := zero_lt_one.trans_le hb
  rw [div_eq_iff ht.ne']
  generalize heq : Real.sqrt (s.grid.t (j+1)) = d
  have he' : 0 < d := heq ▸ he
  have hf : s.grid.t (j+1) = d^2 := by rw [← heq,Real.sq_sqrt ht.le]
  rw [hf]
  field_simp
  ring

variable {h}
theorem heated_insert (hi : i < j) (hk : 0 < κ)
    (hu : r₁ ≤ 1/2) (hb : 1 ≤ b) (hc : 0 ≤ C) (hz : 0 ≤ Z)
    (ha : ThinPrefix s.grid (fun i => h.frozenMask i z) (j+1) (b+2) C)
    (ha' : ThinPrefix s.grid (fun i => h.frozenMask i z') (j+1) (b+2) C)
    (Q : C(UnitTorus,ℝ)) (hQ : ∀ y, h.frozenMask i z y = 0 → h.frozenMask i z' y = 0 → Q y = 0)
    {v : UnitTorusL2} (hv : ScaledEighth v x κ (r₁) (Z*(r₁)^4)) (hj : j < s.grid.k) :
    ‖⟪s.update i Q v,v⟫_ℂ‖ / τ ≤
      priceAt s i * weightedEnergy κ (r₁) x Q *
        (probeUnit hk C Z * (scaleFraction s i j + 1/b)) := by
  have ht := s.grid.pos (j+1)
  have hp := Real.sqrt_pos.mpr ht
  have hh := hv.heat (s:=s) (k:=j+1) hj hp (by linarith only [hp]) hk
  have hw := (h.charged_column (k:=j+1) hj hp hu hb hc ha ha' hk hh).previous i
    (Nat.lt_succ_of_lt hi)
  have hm := weighted_update (s:=s) hk.le hp i hw hw Q
    (fun y hy => hQ y (by simpa only [activeZone,Set.mem_setOf,not_not] using
      (show y ∉ h.activeZone i z from fun hy' => hy (Or.inl hy')))
      (by simpa only [activeZone,Set.mem_setOf,not_not] using
        (show y ∉ h.activeZone i z' from fun hy' => hy (Or.inr hy'))))
  rw [dist_self,zero_div,mul_zero,Real.exp_zero,mul_one] at hm
  refine (div_le_div_of_nonneg_right hm ht.le).trans_eq ?_
  rw [mul_div_assoc,point_factor hi hk hb hc hz]
  rfl

end Room
end Gauge
end Critical.Shield.Method.Vary
