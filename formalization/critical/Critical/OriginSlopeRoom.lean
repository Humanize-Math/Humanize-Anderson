import Critical.OriginSlopeFourth

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance ovBeamSlopeRoomInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem slope_eq (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (z : ℕ → Ω) (l : Fin 4) :
    let a := h.readTape hj hy
    let b := h.contact hj hy
    Slope.vector a l _ h.cube (m.restoredTape W φ h.data.i s.grid j z) =
      Slope.vector b l _ h.cube z := by
  intro a b
  let T := m.restoredTape W φ h.data.i s.grid j
  have hv : a.b.V (T z) = b.b.V z := (h.play_current j z).trans (h.potential j z)
  have he : a.field (T z) = b.field z := by
    rw [← a.field_eq,← b.field_eq,hv]
    rfl
  change Slope.vector a l _ h.cube (T z) = _
  rw [Slope.vector,Slope.vector,he]
  rfl

theorem slope_bound (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (hA : A ≤ -w.1) (z : ℕ → Ω) :
    let a := h.contact hj hy
    a.S*‖a.b.V z‖ ≤ replayCost q 2 B*(a.S/h.data.i.ε^2) := by
  intro a
  let T := m.restoredTape W φ h.data.i s.grid j
  have hv : (h.readTape hj hy).b.V (T z) = a.b.V z :=
    (h.play_current j z).trans (h.potential j z)
  have hs := a.positive
  have hi := h.data.i.positive
  rw [← hv]
  refine (mul_le_mul_of_nonneg_left (h.replay_face hj hy (T z)).1 hs.le).trans ?_
  rw [show a.S*(q.setup.potential/s.startTime) =
    (q.setup.potential/s.startTime*h.data.i.ε^2)*(a.S/h.data.i.ε^2) by
      field_simp [hi.ne',s.startTime_pos.ne'];ring]
  exact mul_le_mul_of_nonneg_right ((h.mass_spread hA).trans (le_abs_self _)) (by positivity)

theorem slope_costs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles) (B J : ℝ)
    (hJ : 0 ≤ J) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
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
  obtain ⟨D,E,C,κ,hD,hE,hC,hκ,h₁⟩ := read_ready W φ m hprof B
  have hv : 0 ≤ rawScale φ := by unfold rawScale; positivity
  let B₀ := replayCost q 2 B
  have hb : 0 ≤ B₀ := abs_nonneg _
  let d := D+16
  have hd : 16 ≤ d := by unfold d; linarith only [hD]
  have hd' : D ≤ d := by unfold d; linarith
  have hk := half_pos hκ
  have h₀ := Slope.scale_rate hE.le hb hC q.setup.beta (J := J) hv
  filter_upwards [h₁,small_sections q.setup.beta,read_controlled W φ m B J q.beta hJ,
    h₀,resolve 1 (2*d) 5 (show 0 < (κ/2)/4 by positivity),eventually_ge_atTop (1:ℝ)] with A hn hn' ht₀ ha₀ hN h₅
  intro s w h hA hlo hhi j hj y hy hr hm a hu hx' N hM hM' M X
  let r := Real.sqrt (time (-y))
  let a' := h.readTape hj.le hy
  let U := m.restoredTape W φ h.data.i s.grid j
  let Y := liftOp a'
  let Q := amplitudeSq h.data.i a.S h.data.g
  have hw : 0 < r := Real.sqrt_pos.mpr (time_pos (-y))
  have he : a.S=r^2 := (Real.sq_sqrt (time_pos (-y)).le).symm
  obtain ⟨hw',-⟩ := hn' _ (s.grid.onArc hj.le hy).short
  obtain ⟨hs,hf,ha⟩ := hn h hA hj hy hu hx'
  have ht' := ht₀ h hA hlo hhi hj.le hy hr hm hu hx'
  have hU := m.restoredTape_meas W φ h.data.i s.grid j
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

