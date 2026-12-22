import Critical.TransitHeatEdgeSize

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatEdgeReadyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot Shot.Backheat

/-- Uniform heated-column estimates on the whole last mesh step,
including the partially traversed observation. -/
structure ArcWindow (s : Gauge W φ m B A) (d n : ℕ) (η C ε : ℝ) : Prop where
  positive : 0 ≤ ε
  length : 2 ≤ aperture A n
  drift : Envelope m A d C η C ε (A^(d+2))
  active : ∀ {w} (h : s.Room w) {j : ℕ} (hj : j < s.grid.k) {y : ℝ}
    (hy : y ∈ s.grid.arc j) {i : ℕ} (hi : i < j),
    let a := h.contact hj.le hy
    let r := aperture A n*Real.sqrt a.S
    s.grid.t (j+1) ≤ A^d*s.grid.t (i+1) → 4*s.grid.t (i+1) ≤ a.S →
    ∀ z x, h.Vacant z x r (s.grid.t (i+1)/8) i j →
    let f := Backheat.pulse a x
    Tight (warm_pos (s.grid.pos (i+1))) x (24*r) ((A^(d+2))^3) (Real.exp (-η*A))
      (returned a (h.faceContact (hi.trans hj)) z f) ∧
    ‖a.G z f‖ ≤ columnSize a C ∧ Local.Ritz h.symbol (h.layer j z) a.S ε (testing r x) univ f

theorem arc_ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d n : ℕ, ∀ᶠ A in atTop, ∀ (s : Gauge W φ m B A),
      ∃ ε : ℝ, ArcWindow s d n η C ε := by
  obtain ⟨C,hC,hw⟩ := pulse_weight (by norm_num : (0:ℝ) ≤ 1)
  obtain ⟨M,c,hM,hc,hr⟩ := pulse_ritz (W := W) (φ := φ) (B := B) q zero_lt_one hw
  obtain ⟨D,κ,hd,hκ,hk⟩ := heat_control_exists
  refine ⟨C,hC,?_⟩
  intro d n
  obtain ⟨α,hα,hg⟩ := gaussian_envelope (D := D) (K := C) m n d zero_lt_one hC hM.le hc hκ
  have hper : ∀ᶠ r in 𝓝[>] (0:ℝ), 2*Real.pi*r ≤ 1 := by
    have hu : ∀ᶠ r in 𝓝 (0:ℝ), 2*Real.pi*r < 1 :=
      (continuous_const.mul continuous_id).continuousAt.eventually (gt_mem_nhds
        (show 2*Real.pi*0 < 1 by norm_num))
    exact (hu.filter_mono nhdsWithin_le_nhds).mono fun _ ht => ht.le
  filter_upwards [meshes hper q.setup,hg,recovery_order d hα hη,
    envelope m n d C hC hη hM.le hc,eventually_ge_atTop (8*(2+1+B+1)+2)] with
    A hπ h₂ h₃ he h₄ s
  obtain ⟨e,hf,ho,hq,hq'⟩ := h₂
  obtain ⟨l,hl,hh⟩ := h₃
  let ε := M*Real.exp (-c*aperture A n)
  have he' : 0 ≤ ε := by unfold ε; positivity
  refine ⟨ε,he',hq',he,?_⟩
  intro w h j hj y hy i hi a r ht hs z x hv f
  have hπ' : 2*Real.pi*Real.sqrt a.S ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h.shot_after hj hy))
      (by positivity)).trans (hπ s.grid j hj)
  have hr' := hr h hj hy (h.shot_unit hj hy) hπ' z x (aperture A n * Real.sqrt a.S)
  rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr a.positive).ne'] at hr'
  have hl' : Real.sqrt a.S ≤ r := le_mul_of_one_le_left
    (Real.sqrt_nonneg _) ((by norm_num : (1:ℝ) ≤ 2).trans hq')
  obtain ⟨hu,hg'⟩ := h.edge_recovered hj hy hi z hk hd hπ' hs hl' zero_le_one hw he' hv hr' hl
  obtain ⟨hm',ht'⟩ := h.edge_amount hj hy hi e ht
  have hm := hh a.positive (s.grid.pos _) (h.shot_order hj hy hi) hq' hq hm' ht'
    (h.edge_loss hj hy hi z e ht h₄ hd hκ ((by norm_num : (0:ℝ) ≤ 2).trans hq') hf ho)
  exact ⟨hu.extend (by simp) hm' hm,hg',hr'⟩

end Gauge
end Critical.Shield.Method.Vary
