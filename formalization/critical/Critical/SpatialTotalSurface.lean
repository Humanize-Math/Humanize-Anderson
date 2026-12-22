import Critical.SpatialTotalSelected

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialTotalSurfaceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot Alarm.OffBall
variable {Y : ℝ} (a : s.Account Y) {b : ℕ → Input} (g : ∀ i, s.Room (b i))
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

variable {F : ℝ} {M' C' : ℕ → ℝ}

private theorem charge_limit {f : UnitTorusL2} {u : ℕ → UnitTorusL2}
    (ht : Tendsto u atTop (𝓝 f))
    (hM : ∀ i, A ≤ M' i) (hC : 0 ≤ C) (hC' : ∀ i, C' i ≤ C)
    (hu : ∀ i, Spatial.Fourth.Charge (u i) T Y (M' i) (C' i) Y) :
    Spatial.Fourth.Charge f T Y A C Y := by
  refine ⟨Spatial.Fourth.Cost.limit (mul_nonneg hC (sq_nonneg _))
    (fun i => (hu i).power.mono (mul_le_mul_of_nonneg_right (hC' i) (sq_nonneg _))) ht,?_⟩
  intro σ n hσ hn h₁ h₂ h₃ h₄
  have hh := ((Sync.heat hσ hn).continuous.tendsto f).comp ht
  obtain ⟨b,_,hb⟩ := (tendstoInMeasure_of_tendsto_Lp hh).exists_seq_tendsto_ae
  have hr : ∀ᵐ v ∂μ, ∀ i, ‖Sync.heat hσ hn (u i) v‖ ≤ C :=
    ae_all_iff.mpr fun i => ((hu i).smooth hσ hn h₁ (h₂.trans (hM i)) h₃ h₄).mono
      (fun _ hx => hx.trans (hC' i))
  filter_upwards [hr,hb] with v hv hlim
  exact le_of_tendsto hlim.norm (.of_forall fun i => hv (b i))

include a in
theorem panel_limit {U : ℝ} (hj : j < s.grid.k) (hp : h.ProbePanel hj U F)
    (he : Tendsto (fun i => |charge Y (g i) h z|) atTop (𝓝 0))
    (hM : ∀ i, A ≤ M' i) (hC : 0 ≤ C) (hC' : ∀ i, C' i ≤ C)
    (hP : ∀ i, (g i).Panel hj z (M' i) (C' i) F) :
    h.Panel hj z A C F := by
  refine ⟨Nat.floor_le s.pos.le,(hP 0).one,(hP 0).nonneg,?_⟩
  intro x l
  obtain ⟨_,_,_,ε,r,h₀,hr,hr',he',hx,hf⟩ := hp z x l
  refine ⟨ε,r,⟨h₀,hr,hr',he',hx,?_⟩,hf⟩
  have ht := h.moving_selected a g hj he
  let f := (m.probes (r₁)).p l x
  have hc : Continuous (fun T : Op => T f) := continuous_id.clm_apply continuous_const
  refine charge_limit ((hc.tendsto _).comp ht) hM hC hC' (fun i => ?_)
  obtain ⟨_,_,h₁,_⟩ := (hP i).test x l
  exact h₁.localize

variable {k J' : ℕ} {ρ q₀ : ℝ} {q₁ q₂ : ℕ → ℝ}

include a in
theorem activity_limit (hk : k ≤ s.grid.k)
    (he : Tendsto (fun i => |charge Y (g i) h z|) atTop (𝓝 0))
    (hq : 0 ≤ q₀) (h₁ : ∀ n, q₀ ≤ q₁ n) (h₂ : ∀ n, q₂ n ≤ q₀)
    (hS : ∀ i, (g i).ActivePrefix z k J' (q₁ i) ρ)
    (hT : ∀ i, (g i).ActivePrefix z k J' (q₂ i) ρ) :
    h.ActivePrefix z k J' q₀ ρ := by
  have ht (l : ℕ) (hl : l < k) := h.frozen_mask_limit g a (hl.trans_le hk) he
  refine ⟨sparse_limit (G:=fun n i => (g n).frozenMask i z) ht
    (fun i _ => (s.grid.pos (i+1)).le) hq h₁ (fun i => (hS i).1),?_⟩
  intro j hj i hi hu x
  refine occupied_limit (ht i (hi.trans hj)) ?_
  exact fun n => (hT n).2 j hj i hi ((mul_le_mul_of_nonneg_right (h₂ n)
    (s.grid.pos (i+1)).le).trans_lt hu) x

end Room
end Gauge
end Critical.Shield.Method.Vary
