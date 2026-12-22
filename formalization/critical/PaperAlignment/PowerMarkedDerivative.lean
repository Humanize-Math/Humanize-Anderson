import PaperAlignment.PowerMarkedCharges
import PaperAlignment.PowerMarkedLine
import Critical.AnnulusContact

/-! Identification of the Gaussian coefficient with a derivative of the actual
dimensionless potential after an arbitrary Cameron–Martin change of the tape. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedDerivativeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Lens.Annular
open scoped ScoreNoise
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (p : Atom)

def markedEntry (T : UnitTorusOperator) :=
  ((a.S^3:ℝ):ℂ) * ⟪markedSource a p.1,(T - a.a.shortGreen a.s) (markedSource a p.2)⟫_ℂ

theorem marked_entry_eq : markedEntry a p (a.G z) =
    ((a.S^3:ℝ):ℂ) * physicalHeatSmoothedKernel (Green.cold a) (a.field z) p := by
  have he : a.G z - a.a.shortGreen a.s =
      a.a.shortGreen a.s * a.field z * a.a.shortGreen a.s :=
    Contact.screened_expansion a.frozen_free (a.inverse z) (a.screened_add z)
  rw [markedEntry,he,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← a.a.sym_short,markedSource,markedSource,a.frozen_free.inverse_apply,a.frozen_free.inverse_apply]
  rfl

theorem marked_entry_deriv {F : ℝ → UnitTorusOperator} {D : UnitTorusOperator}
    (hf : HasDerivAt F (MotionData.sandwich (a.G z) D) 0) :
    HasDerivAt (fun r => markedEntry a p (F r)) (markedJump a z D p) 0 := by
  let L := (((innerSL ℂ (markedSource a p.1)).comp
      (ContinuousLinearMap.apply ℂ UnitTorusL2 (markedSource a p.2))).restrictScalars ℝ)
  have he := (L.hasFDerivAt.comp_hasDerivAt 0 (hf.sub_const (a.a.shortGreen a.s))).const_mul
    ((a.S^3:ℝ):ℂ)
  have hh : ((a.S^3:ℝ):ℂ) * L (MotionData.sandwich (a.G z) D) = markedJump a z D p := by
    change ((a.S^3:ℝ):ℂ) * ⟪markedSource a p.1,(-(a.G z*D*a.G z)) (markedSource a p.2)⟫_ℂ = _
    rw [ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      inner_neg_right,← Shot.green_symm,marked_jump_eq,mul_neg,neg_mul]
  rw [← hh]
  exact he

variable {a z p} {k : ℕ} (hk : k ≤ s.grid.k) (ht : t ∈ s.grid.arc k)

def physicalLine (hk : k ≤ s.grid.k) (ht : t ∈ s.grid.arc k)
    (z : ℕ → Ω) (u : FullNoise) (p : Atom) (r : ℝ) :=
  let a := h.contact hk ht
  let c := Lens.Annular.model a
  markedEntry a p (green c.a c.L ((h.potential_factor hk).choose
    (h.tape k z + r • h.combined noiseSlot k u)))

theorem physical_line_derivative :
    let a := h.contact hk ht
    ∀ᵐ z ∂ν₀, ∀ (u : FullNoise) (p : Atom),
      h.physicalLine hk ht z u p 0 =
        ((a.S^3:ℝ):ℂ) * physicalHeatSmoothedKernel (Green.cold a) (a.field z) p ∧
      HasDerivAt (h.physicalLine hk ht z u p)
        (markedJump a z (h.jointRate noiseSlot k z u) p) 0 := by
  intro a
  let c := Lens.Annular.model a
  let g := h.jointInput noiseSlot hk
  filter_upwards [g.value,g.derivative] with z hz hd
  intro u p
  have he : (h.potential_factor hk).choose (h.tape k z) = a.b.V z :=
    hz.trans (h.potential k z)
  constructor
  · rw [← marked_entry_eq]
    change markedEntry a p (green c.a c.L ((h.potential_factor hk).choose
      (h.tape k z + (0:ℝ) • h.combined noiseSlot k u))) = _
    rw [zero_smul,add_zero,he,c.val]
  · have hh := weak_green_line (a:=z) c g.lip he hd (h.combined noiseSlot k u)
    rw [jointRate,dif_pos hk]
    exact marked_entry_deriv a z p hh

end Room
end Gauge
end Critical.Shield.Method.Vary
