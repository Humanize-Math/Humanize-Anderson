import PaperAlignment.EarlierFocusedCore
import PaperAlignment.EarlierFocusedWindow
import PaperAlignment.EarlierDriftInputs

/-! All frozen probe returns after one conditional resampling. The
boundary may be chosen after the pair has been sampled. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedPhysicalUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3500000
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

variable {k : ℕ}

def EarlierReturnGates (k : ℕ) (x : UnitTorus) (z z' : ℕ → Ω) (U D L κ γ δ : ℝ) :=
  ∀ j < k, ∀ hj : j < s.grid.k, ∀ i, ∀ hi : i ≤ j, ∀ u, ∀ hu : u ∈ s.grid.arc i,
    let b := h.contact (hi.trans hj.le) hu
    let t := s.grid.t (j+1)
    let r := Real.sqrt t
    b.S ≤ t → b.S ≤ D*t →
    ∀ a : UnitTorus, dist x a ≤ U/480 →
      h.Vacant z a (A^2*r) (2*(b.S/16)) i j →
      h.Vacant z' a (A^2*r) (2*(b.S/16)) i j →
      ∀ l, h.EarlierFocusedPrice hj (hi.trans hj.le) hu a ((m.probes r).p l a) z z' L κ γ δ

theorem earlier_focused_physical (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (family : Alarm.Family m) :
    ∃ D J₀ L κ γ α : ℝ, 16 ≤ D ∧ 0 < J₀ ∧ 0 < L ∧ 0 < κ ∧ 0 < γ ∧ 0 < α ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {k : ℕ} (hk : k < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc k),
      ∀ {x : UnitTorus} {U : ℝ}, D*Real.exp t ≤ U →
      3*(U/4) + m.padding φ h.data.i s.grid k ≤ U →
      ∀ᵐ p ∂twins W (testing U x),
        h.EarlierReturnGates k x p.1 p.2 U J₀ L κ γ
          (Real.exp (-(α*(U/2/Real.exp t)))) := by
  obtain ⟨D,K,C,δ,F,η,hD,_,hC,hδ,hF,hη,hf⟩ := earlier_focused_columns W φ m B family
  obtain ⟨M,θ,hM,hθ,hm⟩ := paired_amounts W φ m B family.profiles
  obtain ⟨J₀,G,hJ,hG,hw⟩ := earlier_focus_grid m family
  obtain ⟨L,κ,γ,α,hL,hκ,hγ,hα,hg⟩ := earlier_focused_bill q hC hF hη hδ hG hM (half_pos hθ)
  refine ⟨max D 16,J₀,L,κ,γ,α,le_max_right _ _,hJ,hL,hκ,hγ,hα,?_⟩
  filter_upwards [hf,hm,hw,eventually_ge_atTop (2:ℝ)] with A hf hm hw hA s w h k hk t ht x U hR hu
  have hr := Real.exp_pos t
  have h₁ := (mul_le_mul_of_nonneg_right (le_max_left D 16) hr.le).trans hR
  have h₂ := (mul_le_mul_of_nonneg_right (le_max_right D 16) hr.le).trans hR
  have h₃ : 0 ≤ U := by linarith only [h₂,hr]
  have ht' := (s.grid.onArc hk.le ht).before
  change s.grid.t k ≤ time (-t) at ht'
  rw [time,neg_neg] at ht'
  have ht₀ := Real.sqrt_le_iff.mpr ⟨hr.le,ht'⟩
  have hR₀ : 0 ≤ U/2/Real.exp t := by positivity
  filter_upwards [hf h hk hr ht₀ h₁ hu,
    h.twin_region hk x (show U/2 + m.padding φ h.data.i s.grid k ≤ U by linarith only [hu,h₃])]
      with p hf hh j hj' hj i hi u h₀ b t₁ r hb hb' a ha hz hz' l
  obtain ⟨_,hcol,hcol',hd⟩ := hf j hj' hj a (by rw [dist_comm];linarith only [ha,h₃]) l
  obtain ⟨ht₁,hπ,hw'⟩ := hw s.grid j hj
  have hw₀ := hw' b.positive hb hb' l a
  let f := (m.probes r).p l a
  have h₄ := hg h hi hj h₀ hA hb ht₁ hπ a f p.1 hR₀ hw₀ hz hcol
  have h₅ := hg h hi hj h₀ hA hb ht₁ hπ a f p.2 hR₀ hw₀ hz' hcol'
  have he : Real.exp (-(α*(U/2/Real.exp t))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  intro σ hσ
  refine h.earlier_focused_core hj (hi.trans hj.le) h₀ hL hκ hγ (Real.exp_pos _) he ht₁
    h₄.1 h₅.1 (h₄.2 p.2 hz' hcol' ?_ ?_) hσ
  · refine hd.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg ?_)) hF.le) (s.grid.pos _).le)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (half_le_self h₃) hr.le) hη.le
  intro l' hl' y hy
  have hj₁ : l' < k := (Finset.mem_Ico.mp hl').2.trans hj'
  have hr' : r ≤ Real.exp t := (Real.sqrt_le_sqrt (s.grid.increasing hj' hk.le)).trans ht₀
  refine (hm h hk).earlier_inner hk hM hθ hh ht (by linarith only [h₂])
    (by linarith only [ha]) l' hj₁ y (hy.trans (add_le_add ?_ le_rfl))
  refine (mul_le_mul_of_nonneg_left hr' (by positivity : 0 ≤ U/2/Real.exp t/10)).trans_eq ?_
  field_simp <;> ring

#print axioms earlier_focused_physical
end Room
end Gauge
end Critical.Shield.Method.Vary