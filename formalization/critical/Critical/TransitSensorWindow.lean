import Critical.TransitFixedTail
import Critical.TransitFixedProjection
import Critical.TransitHeatRates
import Critical.TransitHeatScale
import Critical.TransitHeatVolume
import Critical.TransitCloudProgram
import Critical.MeterSensorTrial

noncomputable section
namespace Critical.Shield.Frozen.Reference
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Method Method.Vary Method.Vary.Gauge
local instance transitFixedReadyRefInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β A B : ℝ} {q : Plan β} {m : Method q.setup} {s : Gauge W φ m B A}
local notation "Input" => ℝ × Trajectory.Body × Trajectory.Body

def vectorRate {w : Input} (h : s.Room w) (a : RealAxis.HeatSymbol) (j : ℕ) (z : ℕ → Ω)
    (v : Input) (D : UnitTorusOperator) (x : UnitTorus) :=
  let r := Real.sqrt (s.grid.t (j+1))
  fun i => slope h a j z v D (testing (m.C*(⌊A⌋₊:ℝ)*r) x) ((m.probes r).p i x)

def tested {w : Input} (h : s.Room w) {j : ℕ} (hj : j < s.grid.k) (z : ℕ → Ω)
    {a : RealAxis.HeatSymbol} (ha : Above h.symbol a) (v : Input) (D : UnitTorusOperator)
    (x : UnitTorus) :=
  let r := Real.sqrt (s.grid.t (j+1))
  fun i => h.frozenInserted hj z v D (adjusted h hj z ha ((m.probes r).p i x))

end Critical.Shield.Frozen.Reference

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFixedReadyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Shot.Backheat Critical.Shield.Frozen


/-- All estimates intrinsic to the fixed samples, independent of the
observation center, tangent direction and noise motion. -/
structure FrozenWindow (s : Gauge W φ m B A) (d n : ℕ) (b K η C ε D κ : ℝ)
    (l : ℕ) : Prop where
  kernel : HeatControl D κ
  nonneg : 0 ≤ D
  order : 0 < l
  length : 2 ≤ aperture A n
  drift : Envelope m A d K η C ε (A^(d+2))
  compare : ∀ {w} (h : s.Room w) {j : ℕ} (hj : j < s.grid.k)
    {G : KineticMatrix} (hG : matrixCube G (1/8)) (ha : Above h.symbol (matrixHeat G hG)),
    ∀ z v D x, ‖Reference.vectorRate h (matrixHeat G hG) j z v D x -
      Reference.tested h hj z ha v D x‖ ≤ Real.exp (-η*A)*(‖kinetic v.2.1‖+‖D‖)
  approximate : ∀ {w} (h : s.Room w) {j : ℕ}, j < s.grid.k →
    ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)), Above h.symbol (matrixHeat G hG) →
    ∀ z x i, Local.Ritz (matrixHeat G hG) (h.frozenLayer j z) (s.grid.t (j+1)) ε
      (testing (aperture A n*Real.sqrt (s.grid.t (j+1))) x) Set.univ
      ((m.probes (Real.sqrt (s.grid.t (j+1)))).p i x)
  size : ∀ {w} (h : s.Room w) {j i : ℕ} (hj : j < s.grid.k) (hi : i < s.grid.k),
    i ≤ j → s.grid.t (j+1) ≤ A^d*s.grid.t (i+1) →
    h.compactPrice hj hi C ≤ (A^(d+2))^3
  error : ∀ {w} (h : s.Room w) {j i : ℕ} (hj : j < s.grid.k) (hi : i < s.grid.k),
    i ≤ j → s.grid.t (j+1) ≤ A^d*s.grid.t (i+1) → ∀ z a,
    let R := aperture A n*Real.sqrt (s.grid.t (j+1))
    Backheat.total (s.grid.t (i+1)/16) (4*R) l (h.compactPrice hj hi C)
      (h.warmLoss hj (i := i) C ε) (Reference.expense h hj z hi a R D κ ε C b K) ≤ Real.exp (-η*A)
  period : ∀ {j}, j < s.grid.k → 2*Real.pi*Real.sqrt (s.grid.t (j+1)) ≤ 1
  localized : ∀ {j}, j < s.grid.k → m.Localized (Real.sqrt (s.grid.t (j+1))) b K
  image : ∀ {i j : ℕ}, j < s.grid.k → A*s.grid.t (i+1) ≤ s.grid.t (j+1) →
    ∀ x a, Prefilter (Backheat.double_pos (s.grid.pos (i+1)))
        C 0 ((m.probes (Real.sqrt (s.grid.t (j+1)))).p a x)

/-- The window can be chosen before the cell enlargement and depends
on the spectral gap, the localization constants and the accuracy. -/
theorem frozen_window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) {δ : ℝ} (hδ : 0 < δ) (B : ℝ) {b : ℝ} (hb : 0 < b)
    (K : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    ∃ L : ℝ, ∀ {β : ℝ} {q : Plan β}, q.setup.δ = δ → ∀ {m : Method q.setup}, L ≤ m.C → (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) →
    Alarm.Family m →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d n : ℕ, ∀ᶠ A in atTop, ∀ (s : Gauge W φ m B A),
      ∃ (ε D κ : ℝ) (l : ℕ), 0 ≤ ε ∧ FrozenWindow s d n b K η C ε D κ l := by
  obtain ⟨L,hL⟩ := frozen_projection W φ hδ B hb K hη
  refine ⟨L,?_⟩
  intro β q hq m hm hs h
  obtain ⟨γ,C,hγ,hC,hp⟩ := pulse_preimages h
  obtain ⟨M,c,hM,hc,hr⟩ := frozen_ritz (W:=W) (φ:=φ) (B:=B) hδ hb K
  obtain ⟨D,κ,hd,hκ,hk⟩ := heat_control_exists
  refine ⟨C,hC,?_⟩
  intro d n
  obtain ⟨α,hα,hg⟩ := gaussian_envelope (D := D) (K := K) m n d hb hC hM.le hc hκ
  have hper : ∀ᶠ r in 𝓝[>] (0:ℝ), 2*Real.pi*r ≤ 1 := by
    have hu : ∀ᶠ r in 𝓝 (0:ℝ), 2*Real.pi*r < 1 :=
      (continuous_const.mul continuous_id).continuousAt.eventually (gt_mem_nhds
        (show 2*Real.pi*0 < 1 by norm_num))
    exact (hu.filter_mono nhdsWithin_le_nhds).mono fun _ ht => ht.le
  filter_upwards [meshes hp q.setup,eventually_ge_atTop γ⁻¹,
    hL hq hm hs,meshes hs q.setup,meshes hper q.setup,hg,recovery_order d hα hη,
    envelope m n d K hC hη hM.le hc,eventually_ge_atTop (8*(2+1+B+1)+2)] with
    A hu ht hd' h₁ hπ h₂ h₃ he h₄ s
  obtain ⟨e,hf,ho,hq₁,hq'⟩ := h₂
  obtain ⟨l,hl,hh⟩ := h₃
  have hf' {i j : ℕ} (hj : j < s.grid.k) (hs : A*s.grid.t (i+1) ≤ s.grid.t (j+1))
      {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ s.grid.t (i+1)) :
      ∀ x a, Prefilter hτ C 0 ((m.probes (Real.sqrt (s.grid.t (j+1)))).p a x) := by
    intro x a
    have hz : τ ≤ γ*Real.sqrt (s.grid.t (j+1))^2 := by
      rw [Real.sq_sqrt (s.grid.pos _).le]
      refine hτ'.trans ?_
      rw [← inv_mul_le_iff₀ hγ]
      exact (mul_le_mul_of_nonneg_right ht (s.grid.pos _).le).trans hs
    exact hu s.grid j hj _ hz a x
  refine ⟨M*Real.exp (-c*aperture A n),D,κ,l,by positivity,hk,hd,hl,hq',he,?_,?_,?_,?_,
    fun hj => hπ s.grid _ hj,fun hj => h₁ s.grid _ hj,?_⟩
  · intro w g j hj G hG hG' z v V x
    rw [pi_norm_le_iff_of_nonempty]
    intro a
    rw [Real.norm_eq_abs]
    exact hd' g hj hG hG' z v V x a
  · intro w g j hj G hG hG' z x a
    have h' := (hr hq g hj hG hG' (hπ s.grid j hj) (h₁ s.grid j hj) z x a).2
      (aperture A n*Real.sqrt (s.grid.t (j+1)))
    rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (s.grid.pos _)).ne'] at h'
    exact h'
  · intro w g j i hj hi hij hD
    exact (g.heat_amount hj hi e hij hD).1
  · intro w g j i hj hi hij hD z a R
    obtain ⟨hm',ht'⟩ := g.heat_amount hj hi e hij hD
    exact hh (s.grid.pos _) (s.grid.pos _) (s.grid.increasing (Nat.succ_le_succ hij) hj)
      hq' hq₁ hm' ht' (Reference.expense_bound g hj z hi a e hij hD h₄ hd hκ
        ((by norm_num : (0:ℝ) ≤ 2).trans hq') hf ho)
  intro i j hj hs'
  exact hf' hj hs' _ (div_le_self (s.grid.pos _).le (by norm_num : (1:ℝ) ≤ 8))


namespace FrozenWindow
variable {d n l : ℕ} {b η C ε D κ : ℝ} (p : FrozenWindow s d n b K η C ε D κ l)
include p

/-- At every room the selected decision is constant. The compressed
resolvent still uses the physical matrix, with its input adjusted. -/
theorem sensor_comp (h : s.Room w) (hj : j < s.grid.k) (z : ℕ → Ω)
    (v : Input) (V : UnitTorusOperator) (x : UnitTorus) :
    ‖h.vectorRate j z v V x - h.sensorInserted hj z v V x‖ ≤
      Real.exp (-η*A)*(‖kinetic v.2.1‖+‖V‖) := by
  rw [h.vectorRate_sensor hj, h.sensorInserted_eq hj]
  exact p.compare h hj (Frozen.cube (mul_pos (by norm_num) q.setup.pos) q.setup.small)
    h.frozen_above z v V x

theorem comp (h : s.Room w) (hj : j < s.grid.k) (z : ℕ → Ω)
    (v : Input) (V : UnitTorusOperator) (x : UnitTorus) :
    ‖h.vectorRate j z v V x - h.sensorInserted hj z v V x‖ ≤
      compressionCost K β A η ‖V‖ v := by
  unfold compressionCost
  exact (p.sensor_comp h hj z v V x).trans (le_add_of_nonneg_right (by positivity))

end FrozenWindow
end Gauge
end Critical.Shield.Method.Vary
