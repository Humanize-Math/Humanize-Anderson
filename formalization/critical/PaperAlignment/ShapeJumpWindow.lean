import PaperAlignment.ShapeJumpRitz
import Critical.TransitSensorWindow
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 820000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
open Critical.Shield.Frozen
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open TwoLoop.Return.FinitePart (segment)
open ShapeGauges
local notation "Shape₀" => Set.Icc (0:ℝ) 1

open Shot Shot.Backheat
theorem shapeWindow (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) {δ : ℝ} (hδ : 0 < δ) (B : ℝ) {b : ℝ} (hb : 0 < b)
    (K : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    ∃ L : ℝ, ∀ {β : ℝ} {q : Plan β}, q.setup.δ = δ → ∀ {m : Method q.setup}, L ≤ m.C → (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) →
    Alarm.Family m →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d n : ℕ, ∀ᶠ A in atTop, ∀ (t₀ : Shape₀) (s : Gauge W (segment φ ψ t₀.1 t₀.2) m B A),
      ∃ (ε D κ : ℝ) (l : ℕ), 0 ≤ ε ∧ FrozenWindow s d n b K η C ε D κ l := by
  obtain ⟨L,hL⟩ := shapeProjection W φ ψ hδ B hb K hη
  refine ⟨L,?_⟩
  intro β q hq m hm hs h
  obtain ⟨γ,C,hγ,hC,hp⟩ := pulse_preimages h
  obtain ⟨M,c,hM,hc,hr⟩ := sharedRitz (W:=W) (B:=B) hδ hb K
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
    A hu ht hd' h₁ hπ h₂ h₃ he h₄ t₀ s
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
    exact hd' t₀ g hj hG hG' z v V x a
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

end Gauge
end Critical.Shield.Method.Vary
