import Critical.AnnulusFreeGradientTwinRegion
import PaperAlignment.EarlierProbeShell
import PaperAlignment.EarlierNearRecords
import Critical.AnnulusFreeGradientTwinRaw

/-! Localized full inverse probes and their simultaneous differences. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedColumnsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3100000
set_option Elab.async false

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

local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open RealAxis.HeatSymbol


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R M γ : ℝ} {f : UnitTorusDomain}

open Alarm.OffBall.Collar



open Tangent Tangent.Cylindrical Tangent.Even.Pieces
variable [StandardBorelSpace Ω]

open Shot.Thermal Board

open Channel

def EarlierFocusedWindow (k : ℕ) (x : UnitTorus) (z z' : ℕ → Ω) (R K C γ η : ℝ) :=
  ∀ j < k, ∀ hj : j < s.grid.k, ∀ a : UnitTorus, dist a x ≤ R/2 →
    let t := s.grid.t (j+1)
    let r := Real.sqrt t
    ∀ l : Fin (m.probes r).m, let f := (m.probes r).p l a
      ‖f‖ ≤ K ∧ CompactInput (h.selected hj z f) a r (t*C) γ ∧
        CompactInput (h.selected hj z' f) a r (t*C) γ ∧ ‖h.selected hj z f - h.selected hj z' f‖ ≤ t*η

theorem earlier_focused_columns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m) :
    ∃ D K C γ T α : ℝ, 1 ≤ D ∧ 0 < K ∧ 0 < C ∧ 0 < γ ∧ 0 < T ∧ 0 < α ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {k : ℕ} (hk : k < s.grid.k) {x : UnitTorus} {U r : ℝ}, 0 < r →
      Real.sqrt (s.grid.t k) ≤ r → D*r ≤ U → 3*(U/4) + m.padding φ h.data.i s.grid k ≤ U →
      ∀ᵐ p ∂twins W (testing U x),
        h.EarlierFocusedWindow k x p.1 p.2 U K C γ (T*Real.exp (-(α*(U/r)))) := by
  obtain ⟨D,T,α,hD,hT,hα,hm⟩ := matched_selected W φ m B family.profiles
  obtain ⟨b,K,hb,hp⟩ := family.profiles
  obtain ⟨C,d,hC,hd,hf⟩ := frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos hb K
  let δ := 10*q.setup.δ
  have hδ : 0 < δ := mul_pos (by norm_num) q.setup.pos
  refine ⟨4*D, |K|+1, Real.sqrt (C/δ)+|K|/δ, d/2,T,α/4,by linarith only [hD],
    by positivity,by positivity,by positivity,hT,by positivity,?_⟩
  have hπ : ∀ᶠ r : ℝ in 𝓝[>] 0, 2*Real.pi*r ≤ 1 := by
    have hh : Tendsto (fun r : ℝ => 2*Real.pi*r) (𝓝[>] 0) (𝓝 (2*Real.pi*0)) :=
      (continuous_const.mul continuous_id').continuousWithinAt
    exact (hh.eventually (gt_mem_nhds (by simp : 2*Real.pi*(0:ℝ) < 1))).mono
      fun _ hx => le_of_lt hx
  filter_upwards [hm,Method.meshes (hπ.and hp) q.setup] with A ha hu s w h k hk x U r hr ht hR hu'
  have hD₁ : 0 < D := zero_lt_one.trans_le hD
  have hU : 0 < U := (by positivity : 0 < 4*D*r).trans_le hR
  filter_upwards [h.twin_region hk x hu'] with p hx j hj' hj a hxa t r₁ l f
  have hr₁ : 0 < r₁ := Real.sqrt_pos.mpr (s.grid.pos _)
  have hu₁ : r₁ ≤ r := (Real.sqrt_le_sqrt (s.grid.increasing hj' hk.le)).trans ht
  obtain ⟨hπ',hl⟩ := hu s.grid j hj
  have hz := hf rfl h hj (Frozen.cube hδ q.setup.small) h.frozen_above hπ' hl
  obtain ⟨h₁,h₂⟩ := hz p.1 a l
  obtain ⟨h₃,h₄⟩ := hz p.2 a l
  refine ⟨h₁.trans ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one)),
    earlier_probe_column (h.chosenStage hj p.1) hδ hr₁ hC h₁ h₂,
    earlier_probe_column (h.chosenStage hj p.2) hδ hr₁ hC h₃ h₄,?_⟩
  have he := (h.shared_read hj'.le hx).shrink (y:=a) (ρ:=U/4)
    (by linarith only [hxa])
  have ht₀ : D*r₁ ≤ U/4 := by
    linarith only [mul_le_mul_of_nonneg_left hu₁ (zero_le_one.trans hD),hR]
  refine (ha h hj ht₀ he l).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hT.le) (s.grid.pos _).le)
  rw [show α/4*(U/r) = α*(U/4/r) by ring]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hr₁ hu₁) hα.le

end Room
end Gauge
end Critical.Shield.Method.Vary