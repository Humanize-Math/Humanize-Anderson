import Critical.OriginTouchCosts
import PaperAlignment.ShapeReadControl
import PaperAlignment.ShapeReadBulk

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance segTouchCostsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Paths Shot Outer.Residual.Touch

set_option maxHeartbeats 620000 in
theorem segment_touch_costs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (η χ ψ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles) (B J : ℝ)
    {b : ℝ} (hb₀ : 0 < b) (hJ : 0 ≤ J) (hK : 0 < K) :
    ∀ᶠ A in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1),
    ∀ {s : Gauge W (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) m B A} {w : Input} (h : s.Room w),
    A ≤ -w.1 → -w.1 ≤ 2*A → 1 ≤ A*h.data.g^2 → h.data.g^2 ≤ 64/A →
    ∀ {j : ℕ} (hj : j < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
    h.Activation j (Real.exp (-b*A)) →
    |h.data.c-1| ≤ J*h.data.g^2/h.data.i.ε^2 →
    let a := h.contact hj.le hy
    h.data.i.ε^2 ≤ a.S → a.S^2/h.data.i.ε^4 ≤ A^(1/8:ℝ) →
    ∀ {N : ℝ}, 1 ≤ N → A ≤ 2*N →
    let Q := amplitudeSq h.data.i a.S h.data.g
    Fee (Seed.product P) (Real.sqrt a.S) (root N*Q^2/K)
      (pricePair (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) (Seed.copy W 0) h.data.i a ψ h.data.g h.data.c unitVector unitVector) ∧
    Fee (Seed.product P) (Real.sqrt a.S) (root N*Q/K)
      (massPair (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) (Seed.copy W 0) h.data.i a h.data.g unitVector unitVector) ∧
    Fee (Seed.product P) (Real.sqrt a.S) (root N*Real.sqrt Q/K)
      (target (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) (Seed.copy W 0) h.data.i a ψ h.data.g h.data.c unitVector unitVector) := by
  obtain ⟨D,E,C,κ,hD,hE,hC,hκ,h₁⟩ := segment_read_ready W η χ m hprof B
  obtain ⟨U,ρ,hU,hρ,h₂⟩ := rapid_free (Ω := ℕ → Ω) (δ := β)
  let d := max (D+16) (max (max ψ.radius 2) (max (max η.radius χ.radius) 2))
  have hd : 16 ≤ d := (by linarith only [hD] : 16 ≤ D+16).trans (le_max_left _ _)
  have hd' : D ≤ d := (by linarith : D ≤ D+16).trans (le_max_left _ _)
  have hd₀ : 0 < d := lt_of_lt_of_le (by norm_num) hd
  let k := min (κ/2) ρ
  have hk : 0 < k := lt_min (half_pos hκ) hρ
  let B₀ := replayCost q 2 B
  have hb : 0 ≤ B₀ := abs_nonneg _
  have hh := Touch.segment_unified (B:=B₀) (δ:=β) (V:=segmentScale η χ) (F₀:=rawScale ψ)
    η χ (Seed.copy W 0) ψ hd₀ hk (by unfold segmentScale;positivity)
      (by unfold rawScale;positivity) hC hJ hK (show 0 ≤ U+2 by positivity)
      (beamPrice E B₀ C β)
  filter_upwards [h₁,small_sections q.setup.beta,segment_touch_joint W η χ ψ m B J hb₀ hJ,hh,
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop (16416:ℝ),
    eventually_ge_atTop (2*(ψ.radius+3)),eventually_ge_atTop (2*(max η.radius χ.radius+3))]
      with A hn hn' ht₀ hN h₅ h₆ hψ hφ
  intro tₛ htₛ s w h hA hA' hlo hhi j hj y hy hr hm a hu hx' N hM hM' Q
  let r := Real.sqrt (time (-y))
  have hw : 0 < r := Real.sqrt_pos.mpr (time_pos (-y))
  have he : a.S=r^2 := (Real.sq_sqrt (time_pos (-y)).le).symm
  obtain ⟨hw',hπ⟩ := hn' _ (s.grid.onArc hj.le hy).short
  obtain ⟨-,hf,ha⟩ := hn htₛ h hA hj hy hu hx'
  have ht := ht₀ htₛ h hA hlo hhi hj.le hy hr hm hu hx'
  have hK₀ : Residual.Rapid (a.a.shortGreen a.s) r U ρ :=
    h₂ hw hw' hπ h.cube a rfl he
  have hK₁ : Residual.Rapid (a.a.shortGreen a.s) r (U+2) k := rapid_slow hK₀ he hw hU ht.core.norm hk (min_le_right _ _)
  have hk' : k ≤ κ/2 := min_le_left _ _
  have hf' := h.frame_actual hj.le hy hf (hk'.trans (by linarith only [hκ]))
  let T := jointTape W (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) ψ m s.grid h.data.i j
  have hs : SeparateTape (Seed.product P) T (d*r) :=
    joint_separate W (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) ψ m s.grid h.data.i hj
      ((h.touch_padding (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) hj hy hu).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) hw.le))
      ((h.touch_padding ψ hj hy hu).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) hw.le))
  have hY := beam_slow (hf.lift (D:=d)
    (by intro R hR x₁ x₂ x₃ hm₁; exact ha ((mul_le_mul_of_nonneg_right hd' hw.le).trans hR) hm₁)
    hE.le hd hκ) hk'
  have hi := h.data.i.length_pos
  have he' : h.data.i.length = -w.1 := h.data.size.length
  have ha₁ : 1 ≤ h.data.i.length := (h₅.trans hA).trans_eq he'.symm
  have ha₂ : 16416 ≤ Real.exp h.data.i.length := by
    linarith only [h₆,hA,he',Real.add_one_le_exp h.data.i.length]
  have hg : h.data.g*Real.sqrt h.data.i.length ≤ 16 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt hi.le,he']
    have hn₀ := zero_lt_one.trans_le h₅
    linarith only [(le_div_iff₀ hn₀).mp hhi,mul_le_mul_of_nonneg_left hA' (sq_nonneg h.data.g)]
  refine hN htₛ ha₁ ha₂ (point_clear (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) (hφ.trans hA) h.data) (point_clear ψ (hψ.trans hA) h.data)
    hlo h.data.g_positive hhi hg (point_scale h.data hu hJ hm).1 hx' hM hM' hw' ht hf' hK₁
    (joint_meas W (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) ψ m s.grid h.data.i j) hs ?_ ?_ hY
    (beam_growth hE.le hb hC q.setup.beta h₅) ?_
  · intro z
    rw [back_joint]
    exact restore_field W (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) h.data.i z
  · intro z
    rw [front_joint]
    exact restore_field W ψ h.data.i z
  · intro z
    rw [back_joint]
    exact h.bright_eq hj.le hy z

end Room
end Gauge
end Critical.Shield.Method.Vary
