import Critical.OriginReadReady
import Critical.OriginReadCenter

/-! The centered readout error relative to the cubic initial field
has a fourth-order bound in root mean square. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orReadSquareInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem read_square (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles) (B J : ℝ)
    {b : ℝ} (hb₀ : 0 < b) (hJ : 0 ≤ J) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
    A ≤ -w.1 → 1 ≤ A*h.data.g^2 → h.data.g^2 ≤ 64/A →
    ∀ {j : ℕ} (hj : j < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
    h.Activation j (Real.exp (-b*A)) →
    |h.data.c-1| ≤ J*h.data.g^2/h.data.i.ε^2 →
    let a := h.contact hj.le hy
    h.data.i.ε^2 ≤ a.S → a.S^2/h.data.i.ε^4 ≤ A^(1/8:ℝ) →
    ∀ {N : ℝ}, 1 ≤ N → A ≤ 2*N →
    let F := Trajectory.probeValue (remainder φ (Seed.copy W 0) h.data.i a h.data.g h.data.c)
    (∫ z, ‖Trajectory.centeredRead (Seed.product P) (F 0) z‖^2 ∂ν₀) ≤
        (root N*(amplitudeSq h.data.i a.S h.data.g)^2/16)^2 := by
  obtain ⟨D,E,C,κ,hD,hE,hC,hκ,h₁⟩ := read_ready W φ m hprof B
  obtain ⟨U,ρ,hU,hρ,h₂⟩ := rapid_free (Ω := ℕ → Ω) (δ := β)
  have hd₀ : 0 < D := by linarith only [hD]
  have hv : 0 ≤ rawScale φ := by unfold rawScale; positivity
  have hc := charge_nn hv J
  let G := 2560*U*Residual.charge (rawScale φ) J
  let B₀ := replayCost q 2 B
  have hg : 0 ≤ G := by unfold G;positivity
  have hb : 0 ≤ B₀ := abs_nonneg _
  have hh := Residual.centered_initial (φ := φ) (W := Seed.copy W 0) hd₀ (lt_min hκ hρ)
    (Residual.fullPrice E B₀ C β+G) 3 hv hJ q.setup.beta
  filter_upwards [h₁,small_sections q.setup.beta,read_controlled W φ m B J hb₀ hJ,hh,
    eventually_ge_atTop (1:ℝ)] with A hn hn' ht₀ hN h₅
  intro s w h hA hlo hhi j hj y hy hr hm a hu hx' N hM hM' F
  let r := Real.sqrt (time (-y))
  have hw : 0 < r := Real.sqrt_pos.mpr (time_pos (-y))
  have he : a.S=r^2 := (Real.sq_sqrt (time_pos (-y)).le).symm
  obtain ⟨hw',hπ⟩ := hn' _ (s.grid.onArc hj.le hy).short
  obtain ⟨hs,hf,ha⟩ := hn h hA hj hy hu hx'
  have ht' := ht₀ h hA hlo hhi hj.le hy hr hm hu hx'
  have hT := m.restoredTape_meas W φ h.data.i s.grid j
  have h₃ := hf.localized (P := Seed.product P) hE.le hD hκ.le ha hT (h.read_exact hj.le hy)
  have hK : Residual.Rapid (a.a.shortGreen a.s) r U ρ :=
    h₂ hw hw' hπ h.cube a rfl he
  have h₄ := ht'.born_local hw he hU hK hT (restore_field W φ h.data.i)
  have hcost := Residual.full_nn hE.le (mul_nonneg hb (zero_le_one.trans h₅)) hC q.setup.beta
  have h₆ := Residual.Local.diff
    (h₃.weaken hw hd₀ hcost le_rfl (min_le_left κ ρ))
    (h₄.weaken hw (by norm_num) hg (by linarith only [hD] : 4 ≤ D) (min_le_right κ ρ))
    (Residual.split φ (Seed.copy W 0) h.data.i a h.data.g h.data.c)
  exact hN hlo (sq_pos_of_pos h.data.g_positive) hhi
    (point_scale h.data hu hJ hm).1 hx' hM hM' hw hw' he (add_nonneg hcost hg)
    (total_growth hE.le hb hC q.setup.beta hg h₅) ht' hs h₆

end Room
end Gauge
end Critical.Shield.Method.Vary
