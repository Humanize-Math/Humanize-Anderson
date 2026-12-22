import Critical.TangentSlotNearChoice
import Critical.TangentSlotNearChange
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearLensInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


/-- Simultaneous constants for all real contact times and all the earlier
radii from which the two heat tests can be recovered. -/
structure LensCharges (q : Plan β) where
  D : ℝ
  γ : ℝ
  T : ℝ
  ε : ℝ
  L : ℝ
  κ : ℝ
  hD : 0 ≤ D
  hγ : 0 < γ
  hT : 0 < T
  hε : 0 < ε
  hL : 0 ≤ L
  hκ : 0 < κ
  shell : ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t → ∀ z x, InBall (h.contact hl ht) z x A T ε
  patch : ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {i l : ℕ} (hi : i ≤ l) (hl : l ≤ s.grid.k)
      {u t : ℝ} (hu : u ∈ s.grid.arc i) (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t →
      ∀ {x : UnitTorus} {z : ℕ → Ω}, Board.Rest h i l x (A^2*Real.exp t) z →
      let a := h.contact hl ht
      let b := h.contact (hi.trans hl) hu
      b.S ≤ a.S →
      ‖returned a b z (markedSource a x) - cooled a b x z‖ ≤
        D*A/b.S^2*Real.exp (-(γ*A^2))
  legs : ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {i l : ℕ} (hi : i ≤ s.grid.k) (hl : l ≤ s.grid.k)
      {u t : ℝ} (hu : u ∈ s.grid.arc i) (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t →
      let a := h.contact hl ht
      let b := h.contact hi hu
      4*b.S ≤ a.S →
      (∀ y z, Board.LocalLeg (warm_pos b.positive)
        (cooled a b y z) y (Real.exp t) κ (L/b.S^2)) ∧
      ∀ {x y : UnitTorus} {R : ℝ}, 0 ≤ R → dist x y ≤ R/240 →
      ∀ {z z' : ℕ → Ω},
      (∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
        s.potentialAt l w z (v:H) = s.potentialAt l w z' (v:H)) →
      Board.LocalLeg (warm_pos b.positive) (cooled a b y z - cooled a b y z')
        y (Real.exp t) κ (L/b.S^2*Real.exp (-(κ/3000*(R/Real.exp t))))

theorem lens_charges (q : Plan β) : Nonempty (LensCharges q) := by
  obtain ⟨D,γ,hD,hγ,hp⟩ := twin_patch q
  obtain ⟨T,ε,hT,hε,ht⟩ := live_shell q
  obtain ⟨L,κ,hL,hκ,hl⟩ := chosen_legs q
  exact ⟨⟨D,γ,T,ε,L,κ,hD,hγ,hT,hε,hL,hκ,ht,hp,hl⟩⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
