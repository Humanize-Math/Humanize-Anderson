import PaperAlignment.EarlierFocusedPhysical

/-! Deterministic one-sample column bounds at every center, without any
restriction from the radius of a later resampling ball. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedBulkUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2500000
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

def EarlierFocusBulk (J₀ C d L κ γ : ℝ) :=
  ∀ j, ∀ hj : j < s.grid.k,
    let t := s.grid.t (j+1)
    let r := Real.sqrt t
    ∀ z a l, let f := (m.probes r).p l a
      CompactInput (h.selected hj z f) a r (t*C) d ∧
      ∀ i, ∀ hi : i ≤ j, ∀ u, ∀ hu : u ∈ s.grid.arc i,
      let b := h.contact (hi.trans hj.le) hu
      b.S ≤ t → b.S ≤ J₀*t →
      h.Vacant z a (A^2*r) (2*(b.S/16)) i j →
      h.EarlierFocusedPrice hj (hi.trans hj.le) hu a f z z L κ γ 1

theorem earlier_focused_bulk (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m) :
    ∃ J₀ C d L κ γ : ℝ, 0 < J₀ ∧ 0 < C ∧ 0 < d ∧ 0 < L ∧ 0 < κ ∧ 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w), h.EarlierFocusBulk J₀ C d L κ γ := by
  obtain ⟨b,K,hb,hp⟩ := family.profiles
  obtain ⟨C,d,hC,hd,hf⟩ := frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos hb K
  let δ := 10*q.setup.δ
  have hδ : 0 < δ := mul_pos (by norm_num) q.setup.pos
  let V := Real.sqrt (C/δ)+|K|/δ
  have hV : 0 < V := by unfold V; positivity
  obtain ⟨J₀,G,hJ,hG,hw⟩ := earlier_focus_grid m family
  obtain ⟨L,κ,γ,α,hL,hκ,hγ,_,hg⟩ := earlier_focused_bill q hV zero_lt_one zero_lt_one
    (half_pos hd) hG zero_lt_one zero_lt_one
  refine ⟨J₀,V,d/2,L,κ,γ,hJ,hV,half_pos hd,hL,hκ,hγ,?_⟩
  filter_upwards [Method.meshes hp q.setup,hw,eventually_ge_atTop (2:ℝ)] with
    A hmesh hw hA s w h j hj t r z a l f
  obtain ⟨ht,hπ,hw'⟩ := hw s.grid j hj
  have hz := hf rfl h hj (Frozen.cube hδ q.setup.small) h.frozen_above hπ (hmesh s.grid j hj)
  obtain ⟨h₁,h₂⟩ := hz z a l
  have hr : 0 < r := Real.sqrt_pos.mpr (s.grid.pos _)
  have hc := earlier_probe_column (h.chosenStage hj z) hδ hr hC h₁ h₂
  refine ⟨hc,?_⟩
  intro i hi u h₀ b hb hb' hv σ hσ
  have h₄ := hg h hi hj h₀ hA hb ht hπ a f z (le_refl 0) (hw' b.positive hb hb' l a) hv hc
  refine h.earlier_focused_core hj (hi.trans hj.le) h₀ hL hκ hγ zero_lt_one le_rfl ht
    h₄.1 h₄.1 ?_ hσ
  simpa only [mul_zero,neg_zero,Real.exp_zero,sub_self] using
    h₄.2 z hv hc (by rw [sub_self,norm_zero];exact mul_nonneg (s.grid.pos _).le (by positivity))
      (by intros;simp)

end Room
end Gauge
end Critical.Shield.Method.Vary