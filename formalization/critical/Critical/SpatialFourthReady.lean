import Critical.SpatialFourthRadius
import Critical.TransitFixedProjection

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthReadyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

set_option Elab.async false
variable {θ : ℝ}

def ProbePanel (h : s.Room w) (hj : j < s.grid.k) (D F : ℝ) : Prop :=
  ∀ (z : ℕ → Ω) (x : UnitTorus) (l : Fin (m.probes (r₁)).m),
    let f := (m.probes (r₁)).p l x
    ‖f‖ ≤ D ∧ (∀ᵐ y ∂μ, ‖f y‖ ≤ D/τ) ∧ ‖h.selected hj z f‖ ≤ τ*D ∧
    ∃ ε r, 0 ≤ ε ∧ 0 < r ∧ r ≤ 1 ∧ ε*τ < r^2 ∧
      Local.Ritz (decisionMatrix) (h.frozenLayer j z) τ ε (testing (range₀) x) univ f ∧
      entryBound s j f r ≤ F

theorem probe_panels (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (B : ℝ)
    {b : ℝ} (hb : 0 < b) (K : ℝ) (hθ : 0 ≤ θ) :
    ∃ L : ℝ, ∀ {m : Method q.setup}, L ≤ m.C →
      (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Family m →
      ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
        {j : ℕ} (hj : j < s.grid.k), h.ProbePanel hj D (Real.exp (-θ*A)) := by
  obtain ⟨C,d,hC,hd,hh⟩ := frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos hb K
  refine ⟨(4*(θ+56)+4)/d,?_⟩
  intro m hm hp k
  obtain ⟨T,hT,ht⟩ := k.uniform_size
  let δ := 10*q.setup.δ
  have hδ : 0 < δ := mul_pos (by norm_num) q.setup.pos
  let D := max T (max K (K/δ))
  refine ⟨D,hT.trans (le_max_left _ _),?_⟩
  have hπ : ∀ᶠ r in 𝓝[>] (0:ℝ), 2*Real.pi*r ≤ 1 :=
    (show ∀ᶠ r in 𝓝 (0:ℝ), 2*Real.pi*r ≤ 1 from
      (continuous_const.mul continuous_id).continuousAt.eventually
        (ge_mem_nhds (show (2*Real.pi)*(0:ℝ) < 1 by norm_num))).filter_mono nhdsWithin_le_nhds
  filter_upwards [meshes ((hπ.and hp).and ht) q.setup,eventually_ge_atTop C,
    eventually_ge_atTop ((2+4*(K^2/δ + 1))/δ)] with A hA hC' ha s w h j hj z x i f
  obtain ⟨⟨h₁,h₂⟩,h₅⟩ := hA s.grid j hj
  obtain ⟨h₃,h₄⟩ := hh rfl h hj (Frozen.cube hδ q.setup.small) h.frozen_above h₁ h₂ z x i
  have ht := s.grid.pos (j+1)
  have hc : ‖h.selected hj z‖ ≤ s.grid.t (j+1) / δ :=
    Frozen.Reference.bound h hj z h.frozen_above
  refine ⟨h₃.trans ((le_max_left _ _).trans (le_max_right _ _)),?_,?_,
    C*Real.exp (-d*(m.C*(⌊A⌋₊:ℝ)*Real.sqrt (s.grid.t (j+1))/Real.sqrt (s.grid.t (j+1)))),
    Real.exp (-(θ+56)*A),by positivity,Real.exp_pos _,?_,?_,h₄ _,?_⟩
  · have hu := h₅ i x
    rw [Real.sq_sqrt ht.le] at hu
    exact hu.mono fun y hy => hy.trans (div_le_div_of_nonneg_right (le_max_left _ _) ht.le)
  · refine ((h.selected hj z).le_opNorm f).trans ((mul_le_mul_of_nonneg_left h₃
      (norm_nonneg _)).trans ?_)
    have hk : 0 ≤ K := (norm_nonneg _).trans h₃
    refine (mul_le_mul_of_nonneg_right hc hk).trans ?_
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) ht.le
  · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hθ]) s.pos.le)
  · exact entry_radius (by linarith only [s.large]) (Real.sqrt_pos.mpr ht)
      (s.grid.unit _ hj) hθ hd hC hC' hm
  · exact entry_bound s.pos (s.grid.unit _ hj) h₃ ha

end Room
end Gauge
end Critical.Shield.Method.Vary
