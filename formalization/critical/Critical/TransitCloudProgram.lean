import Critical.TransitCloudOne
import Critical.MeterSensorTrial
import Critical.TransitCloudNested

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitCloudProgramInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot

def compressionCost (K β A η Z : ℝ) (v : Input) :=
  Real.exp (-η*A)*(‖kinetic v.2.1‖+Z) + 128*‖kinetic v.2.1‖*K^2/β^2

structure Interior (s : Gauge W φ m B A) (K η C ε : ℝ) (n : ℕ) : Prop where
  comp : ∀ {w} (h : s.Room w) {j} (hj : j < s.grid.k), ∀ z v D x,
    ‖h.vectorRate j z v D x - h.sensorInserted hj z v D x‖ ≤
      compressionCost K β A η ‖D‖ v
  image : ∀ {w} (h : s.Room w) {i j : ℕ} (hj : j < s.grid.k), A*s.grid.t (i+1) ≤ s.grid.t (j+1) →
    ∀ z x a, Prefilter (div_pos (s.grid.pos (i+1)) (by norm_num : (0:ℝ) < 16))
        C 0 (h.sensorInput hj z ((m.probes (Real.sqrt (s.grid.t (j+1)))).p a x))
  approximate : ∀ {w} (h : s.Room w) {j} (hj : j < s.grid.k), ∀ z x a,
    Local.Ritz h.symbol (h.layer j z) (s.grid.t (j+1)) ε
      (testing (aperture A n*Real.sqrt (s.grid.t (j+1))) x) Set.univ
      (h.sensorInput hj z ((m.probes (Real.sqrt (s.grid.t (j+1)))).p a x))

/-- Every microscopic grid enjoys the same estimates. The threshold on
compression depends on the uniform localization parameters only. -/
theorem late_interior (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (B : ℝ) {b : ℝ} (hb : 0 < b)
    (K : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    ∃ L : ℝ, ∀ {m : Method q.setup}, L ≤ m.C → (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) →
    Alarm.Family m →
    ∃ C M c : ℝ, 0 ≤ C ∧ 0 < M ∧ 0 < c ∧
    ∀ᶠ A in atTop, ∀ (s : Gauge W φ m B A) (n : ℕ),
      Interior s K η C (M*Real.exp (-c*aperture A n)) n := by
  obtain ⟨L,hL⟩ := sensor_projection W φ q.setup.pos B hb K hη
  refine ⟨L,?_⟩
  intro m hm hs h
  obtain ⟨γ,C,hγ,hC,hp⟩ := pulse_preimages h
  obtain ⟨M,c,hM,hc,hr⟩ := frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos hb K
  have hd₁ := q.setup.pos
  refine ⟨(1+4/(10*q.setup.δ))*C,M,c,by positivity,hM,hc,?_⟩
  have hπ : ∀ᶠ r in 𝓝[>] (0:ℝ), 2*Real.pi*r ≤ 1 :=
    (show ∀ᶠ r in 𝓝 (0:ℝ), 2*Real.pi*r ≤ 1 from
      (continuous_const.mul continuous_id).continuousAt.eventually
        (ge_mem_nhds (show (2*Real.pi)*(0:ℝ) < 1 by norm_num))).filter_mono nhdsWithin_le_nhds
  filter_upwards [meshes (hπ.and hs) q.setup,meshes hp q.setup,eventually_ge_atTop γ⁻¹,
    hL (q:=q) rfl hm hs] with A ha hu hg hd s n
  constructor
  · intro w g j hj z v V x
    exact (hd g hj z v V x).trans (le_add_of_nonneg_right (by positivity))
  · intro w g i j hj ht z x a
    have he : s.grid.t (i+1)/16 ≤ γ*Real.sqrt (s.grid.t (j+1))^2 := by
      rw [Real.sq_sqrt (s.grid.pos _).le]
      refine (div_le_self (s.grid.pos _).le (by norm_num : (1:ℝ) ≤ 16)).trans ?_
      rw [← inv_mul_le_iff₀ hγ]
      exact (mul_le_mul_of_nonneg_right hg (s.grid.pos _).le).trans ht
    refine g.sensor_prefilter hj z ?_ (hu s.grid j hj _ he a x)
    exact div_le_div_of_nonneg_right
      ((le_mul_of_one_le_left (s.grid.pos (i+1)).le (by linarith only [s.large] : 1 ≤ A)).trans ht)
      (by norm_num)
  · intro w g j hj z x a
    obtain ⟨h₁,h₂⟩ := ha s.grid j hj
    have hh := (hr (q:=q) rfl g hj
      (Frozen.cube (mul_pos (by norm_num) q.setup.pos) q.setup.small) g.frozen_above h₁ h₂ z x a).2 (aperture A n*Real.sqrt (s.grid.t (j+1)))
    rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (s.grid.pos _)).ne'] at hh
    exact g.sensor_ritz hj z hh

end Gauge
end Critical.Shield.Method.Vary
