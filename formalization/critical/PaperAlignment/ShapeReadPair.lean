import Critical.OriginBeamRoom
import Critical.OriginSlopeRoom
import PaperAlignment.ShapeReadControl

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance segBeamRoomInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual TwoLoop.Return Charge

open Shot

variable {σ : ℝ}



theorem segment_three_costs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles) (B J : ℝ)
    (hJ : 0 ≤ J) :
    ∀ᶠ A in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1),
    ∀ {s : Gauge W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input} (h : s.Room w),
    A ≤ -w.1 → 1 ≤ A*h.data.g^2 → h.data.g^2 ≤ 64/A →
    ∀ {j : ℕ} (hj : j < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
    h.Activation j (Real.exp (-β*A)) →
    |h.data.c-1| ≤ J*h.data.g^2/h.data.i.ε^2 →
    let a := h.contact hj.le hy
    h.data.i.ε^2 ≤ a.S → a.S^2/h.data.i.ε^4 ≤ A^(1/8:ℝ) →
    ∀ {N : ℝ}, 1 ≤ N → A ≤ 2*N →
    let X := liftOp a
    let T := lit h.data.i B a.S (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) W
    let M := root N*(beamRate A*amplitudeSq h.data.i a.S h.data.g)/16
    Charged (Seed.product P) (account a.S X X) M ∧
    Charged (Seed.product P) (account a.S X T) M ∧
    Charged (Seed.product P) (account a.S X (fun z => T z * X z)) M := by
  obtain ⟨D,E,C,κ,hD,hE,hC,hκ,h₁⟩ := segment_read_ready W φ ψ m hprof B
  have hv : 0 ≤ segmentScale φ ψ := by unfold segmentScale; positivity
  let B₀ := replayCost q 2 B
  have hb : 0 ≤ B₀ := abs_nonneg _
  let d := D+16
  have hd : 16 ≤ d := by unfold d; linarith only [hD]
  have hd' : D ≤ d := by unfold d; linarith
  have hk := half_pos hκ
  have h₀ := beam_rate hE.le hb (abs_nonneg B) hC q.setup.beta (J := J) hv
  filter_upwards [h₁,small_sections q.setup.beta,segment_read_controlled W φ ψ m B J q.beta hJ,
    h₀,resolve 1 d 5 hk,eventually_ge_atTop (1:ℝ)] with A hn hn' ht₀ ha₀ hN h₅
  intro tₛ htₛ s w h hA hlo hhi j hj y hy hr hm a hu hx' N hM hM' X T M
  let r := Real.sqrt (time (-y))
  let a' := h.readTape hj.le hy
  let U := m.restoredTape W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) h.data.i s.grid j
  let Y := liftOp a'
  let Z := lamp (j := j) h.data.i B a.S
  let Q := amplitudeSq h.data.i a.S h.data.g
  let B' := a.S*(B/h.data.i.ε^2)
  have hw : 0 < r := Real.sqrt_pos.mpr (time_pos (-y))
  have he : a.S=r^2 := (Real.sq_sqrt (time_pos (-y)).le).symm
  obtain ⟨hw',-⟩ := hn' _ (s.grid.onArc hj.le hy).short
  obtain ⟨hs,hf,ha⟩ := hn htₛ h hA hj hy hu hx'
  have ht' := ht₀ htₛ h hA hlo hhi hj.le hy hr hm hu hx'
  have hU := m.restoredTape_meas W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) h.data.i s.grid j
  have hY : Beam Y r (beamPrice E (B₀*A) C β) d (κ/2) :=
    hf.lift (by intro R hR x₁ x₂ x₃ hm₁; exact ha ((mul_le_mul_of_nonneg_right hd' hw.le).trans hR) hm₁) hE.le hd hκ
  have hB := (s.start 0).hb
  have hZ : Spot Z B' := lamp_spot h.data.i hB.le a.positive
  have hZ' (z : ℕ → Ω) : Z (U z) = T z := by
    change (a.S:ℂ) • torusMultiplication (clampedPotential B h.data.i.strength h.data.i.ε
      (Resampling.field (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) (Seed.copy W 0) h.data.i (restore W z))) = _
    rw [restore_field W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ)]
    rfl
  have hY' (z : ℕ → Ω) : Y (U z) = X z := h.bright_eq hj.le hy z
  have hy₀ : Illuminated (P := Seed.product P) U Y (liftPrice (segmentScale φ ψ) J β*Q) := by
    intro f
    simp_rw [hY']
    exact ht'.lift f
  have hz₀ : Illuminated (P := Seed.product P) U Z (segmentScale φ ψ*Q) :=
    ht'.toFree.lamp_bound hB.le hU (restore_field W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) h.data.i)
  have hi := h.data.i.positive
  have hp := a.positive
  have hQ : 1 ≤ A*Q := by
    have hu' := (point_scale h.data hu hJ hm).1
    rw [show Q = h.data.g^2*(a.S^2/h.data.i.ε^4) by unfold Q amplitudeSq;ring,← mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hlo hu'
  have hc := ha₀ hQ (show 0 ≤ a.S/h.data.i.ε^2 by positivity)
    (by rw [div_pow,← pow_mul];exact hx')
  rw [abs_of_pos hB,show B*(a.S/h.data.i.ε^2) = B' by unfold B'; ring] at hc
  obtain ⟨c₁,c₂,c₃,c₄,c₅,c₆,c₇⟩ := hc
  have h₂ : Invoice (Seed.product P) U r d (κ/2) (A^5) (beamRate A*Q) N (readRadius A) :=
    ⟨hN c₇ hM hM' (by positivity) (by rw [one_mul]),hw',hk,hU,
      fun hR hr' => hs hR ((mul_le_mul_of_nonneg_right hd' hw.le).trans hr')⟩
  have h₃ : Priced (Seed.product P) U r d (κ/2) (A^5) (beamRate A*Q) Y :=
    ⟨⟨_,c₁,hY⟩,hy₀.weaken c₄⟩
  have h₄ : Priced (Seed.product P) U r d (κ/2) (A^5) (beamRate A*Q) Z :=
    ⟨⟨_,c₂,hZ.beam hw hY.radius _⟩,hz₀.weaken c₅⟩
  have h₆ : Priced (Seed.product P) U r d (κ/2) (A^5) (beamRate A*Q) (fun u => Z u * Y u) :=
    ⟨⟨_,c₃,hZ.post hY⟩,(hZ.price hY hy₀ hU).weaken c₆⟩
  have hh := And.intro (h₂.apply h₃ h₃) (And.intro (h₂.apply h₃ h₄) (h₂.apply h₃ h₆))
  simp only [couple,hY',hZ',← he] at hh
  exact hh

theorem segment_slope_costs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles) (B J : ℝ)
    (hJ : 0 ≤ J) :
    ∀ᶠ A in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1),
    ∀ {s : Gauge W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input} (h : s.Room w),
    A ≤ -w.1 → 1 ≤ A*h.data.g^2 → h.data.g^2 ≤ 64/A →
    ∀ {j : ℕ} (hj : j < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
    h.Activation j (Real.exp (-β*A)) →
    |h.data.c-1| ≤ J*h.data.g^2/h.data.i.ε^2 →
    let a := h.contact hj.le hy
    h.data.i.ε^2 ≤ a.S → a.S^2/h.data.i.ε^4 ≤ A^(1/8:ℝ) →
    ∀ {N : ℝ}, 1 ≤ N → A ≤ 2*N →
    let M := root N*(beamRate A*amplitudeSq h.data.i a.S h.data.g)/16
    let X := fun l => Slope.vector a l _ h.cube
    (∀ l z, ‖X l z unitVector‖ ≤ A^3) ∧
      ∀ l k, Charged (Seed.product P) (account a.S (X l) (X k)) M := by
  obtain ⟨D,E,C,κ,hD,hE,hC,hκ,h₁⟩ := segment_read_ready W φ ψ m hprof B
  have hv : 0 ≤ segmentScale φ ψ := by unfold segmentScale; positivity
  let B₀ := replayCost q 2 B
  have hb : 0 ≤ B₀ := abs_nonneg _
  let d := D+16
  have hd : 16 ≤ d := by unfold d; linarith only [hD]
  have hd' : D ≤ d := by unfold d; linarith
  have hk := half_pos hκ
  have h₀ := Slope.scale_rate hE.le hb hC q.setup.beta (J := J) hv
  filter_upwards [h₁,small_sections q.setup.beta,segment_read_controlled W φ ψ m B J q.beta hJ,
    h₀,resolve 1 (2*d) 5 (show 0 < (κ/2)/4 by positivity),eventually_ge_atTop (1:ℝ)] with A hn hn' ht₀ ha₀ hN h₅
  intro tₛ htₛ s w h hA hlo hhi j hj y hy hr hm a hu hx' N hM hM' M X
  let r := Real.sqrt (time (-y))
  let a' := h.readTape hj.le hy
  let U := m.restoredTape W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) h.data.i s.grid j
  let Y := liftOp a'
  let Q := amplitudeSq h.data.i a.S h.data.g
  have hw : 0 < r := Real.sqrt_pos.mpr (time_pos (-y))
  have he : a.S=r^2 := (Real.sq_sqrt (time_pos (-y)).le).symm
  obtain ⟨hw',-⟩ := hn' _ (s.grid.onArc hj.le hy).short
  obtain ⟨hs,hf,ha⟩ := hn htₛ h hA hj hy hu hx'
  have ht' := ht₀ htₛ h hA hlo hhi hj.le hy hr hm hu hx'
  have hU := m.restoredTape_meas W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) h.data.i s.grid j
  have hY : Beam Y r (beamPrice E (B₀*A) C β) d (κ/2) :=
    hf.lift (by intro R hR x₁ x₂ x₃ hm₁; exact ha ((mul_le_mul_of_nonneg_right hd' hw.le).trans hR) hm₁) hE.le hd hκ
  have hi := h.data.i.positive
  have hp := a.positive
  have hQ : 1 ≤ A*Q := by
    have hu' := (point_scale h.data hu hJ hm).1
    rw [show Q = h.data.g^2*(a.S^2/h.data.i.ε^4) by unfold Q amplitudeSq;ring,← mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hlo hu'
  have hc := ha₀ hQ (show 0 ≤ a.S/h.data.i.ε^2 by positivity)
    (by rw [div_pow,← pow_mul];exact hx')

  obtain ⟨h₀',c₁,c₂,c₃⟩ := hc
  let Z := fun l => Slope.vector a' l _ h.cube
  have hZ (l : Fin 4) (z) : Z l (U z) = X l z := h.slope_eq hj.le hy z l
  have hl : D ≤ 2*d := by linarith only [hd,hd']
  have h₂ : Invoice (Seed.product P) U r (2*d) ((κ/2)/4) (A^5) (beamRate A*Q) N (readRadius A) :=
    ⟨hN c₃ hM hM' (by positivity) (by rw [one_mul]),hw',by positivity,hU,
      fun hR hr' => hs hR ((mul_le_mul_of_nonneg_right hl hw.le).trans hr')⟩
  have h₃ (l : Fin 4) : Priced (Seed.product P) U r (2*d) ((κ/2)/4) (A^5) (beamRate A*Q) (Z l) := by
    refine ⟨⟨_,c₁,Slope.beam l h.cube rfl hf hY hk⟩,?_⟩
    refine Illuminated.weaken ?_ c₂
    intro f
    simp_rw [hZ]
    exact Slope.fourth l h.cube ht' (by positivity) (h.slope_bound hj.le hy hA) f
  constructor
  · intro l z
    rw [← hZ]
    refine (Slope.vector_size l h.cube hf _ _).trans ?_
    rw [Shot.unit_norm,mul_one]
    exact h₀'
  intro l k
  have hh := h₂.apply (h₃ l) (h₃ k)
  simp only [couple,hZ,← he] at hh
  exact hh

end Room
end Gauge
end Critical.Shield.Method.Vary
