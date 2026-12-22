import Critical.TransitBoardJumpRow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance jumpPairedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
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


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open LinearFlow
variable {ℓ : ℕ}

namespace DeckFace

variable (p : g.DeckFace y ℓ) (h : g.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y
local notation "E₀" => h.safe ℓ
open LinearFlow.Meter
open Shot (shortAt channel flow_read)
open Tangent Tangent.Match

theorem span_coefficient (k : Grid 4) :
    (shortAt (c₀) k)⁻¹ = refSum t₀ (kinetic w.2.1) k := by
  have hh : (c₀).S = t₀ := by
    change Real.exp (- -y)^2 = _
    rw [neg_neg]
    rfl
  have hx := (room_small h).le
  have he : (refSum t₀ (kinetic w.2.1) k)⁻¹ =
      cutoffGreenSymbol t₀ (refSymbol (kinetic w.2.1) k) :=
    (eq_inv_of_mul_eq_one_left (cutoffGreenSymbol_mul_regularized (Mass.pos y)
      (refSymbol_pos hx k))).symm
  rw [← inv_inj,inv_inv,shortAt,hh,p.mode_symbol h,he]
  rfl


private theorem short_zero : shortAt (c₀) 0 = (c₀).base := by
  have he : matrixSymbol h.data.G 0 = 1 := by
    simp [matrixSymbol,matrixForm,periodicFrequency,gridPoint]
  unfold shortAt
  change cutoffGreenSymbol (c₀).S (matrixSymbol h.data.G 0) = _
  rw [he]
  rfl

theorem factor_one : p.modeFactor h 0 = 1 := by
  rw [modeFactor,← p.span_coefficient,p.short_zero,inv_pow,
    inv_mul_cancel₀ (sq_pos_of_pos (c₀).base_pos).ne']

theorem paired_zero (hw : ∀ᶠ u in 𝓝 w, g.Room u) (σ : ℝ)
    (X : Tangent.Match.Velocity Lifts.MatrixData) :
    Cubic.paired ν₀ (h.records σ X ℓ y) 0 =
      p.physicalRow h hw 0 (forward σ w.2.1.2.1 X) := by
  let c := h.contact p.bound p.arc
  let v := forward σ w.2.1.2.1 X
  let U := fun z => h.tangentJet ℓ z v
  have hv : -c.s = y := neg_neg _
  have hs : c.base^2/(shortAt c 0 * shortAt c 0) = 1 := by
    rw [show shortAt c 0 = c.base from p.short_zero h,← sq,
      div_self (sq_pos_of_pos c.base_pos).ne']
  have he : ((h.records σ X ℓ y) 0 0).tangent =
      (E₀).indicator (fun z => Shot.channel 0 0 (p.tangentMap h z v)) := by
    funext z
    have hh := flow_read c (E₀) U v.2.1 0 0 z
    rw [hv,hs] at hh
    simp only [one_smul] at hh
    exact hh
  have hi := (Shot.channel 0 0).integrable_comp (p.finite_tangent h hw v)
  rw [Cubic.paired,Difference.Fourth.even_zero,Cubic.avg,he,integral_indicator (h.safe_meas p.bound)]
  refine (integral_re hi).symm.trans ?_
  change _ = ∫ z in (E₀), p.modeFactor h 0 * obs 0 (p.tangentMap h z v) ∂ν₀
  simp only [factor_one,one_mul]
  rfl

end DeckFace
end Gauge
end Critical.Shield.Method.Vary
