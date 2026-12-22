import Critical.TransitArcJetTotal


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcTurnStrongInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance arcTurnStrongTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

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
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}

open Outer.Residual
variable {E : Set (ℕ → Ω)}

open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

namespace Room
open Cubic (Channels readings commonGap)
open Cubic.Warm
variable {x : State} (h : s.Room (-A,x,0)) (hw : ∀ᶠ u in 𝓝 (-A,x,(0:State)), s.Room u)
local notation "τ₀" => s.grid.logPoint (j+1)


open Tangent.Even
variable {γ t : ℝ}

include hw in
theorem switch_total_tight {i : ℕ} (X : Bloc) (hj : j ≤ s.grid.k) (hn : 1 ≤ N) (hl : N ≤ A)
    (hσ : 0 ≤ σ) (he : JumpWindow A b C γ q.setup.loss.K K)
    (hg : ∀ l ∈ Ico i j, ∀ h₀ : l < s.grid.k, h.GapAt h₀ (forward t x.2.1 X) σ b C γ) :
    Cubic.jumps s.grid.logPoint (h.kineticTrace t X) i j ≤ σ/N := by
  let L₀ := jumpLimit K A b σ
  have hh : 0 ≤ L₀ := by
    have hc := zero_le_one.trans (he.cells zero_lt_one le_rfl).one
    unfold L₀ jumpLimit
    positivity
  have hp := zero_lt_one.trans_le hn
  have hcount : ((Finset.Ico i j).card:ℝ) ≤ q.setup.loss.K*A := by
    rw [Nat.card_Ico]
    exact (Nat.cast_le.mpr ((Nat.sub_le _ _).trans hj)).trans s.grid.count
  refine le_trans (b:=∑ _l ∈ Finset.Ico i j, L₀) (Finset.sum_le_sum ?_) ?_
  · intro l hh'
    have h₀ := Finset.mem_Ico.mp hh'
    have hj' := h₀.2.trans_le hj
    obtain ⟨U,V,p,q₁,c,d,h₁,h₂,hgap⟩ := hg l h₀ hj'
    refine (h.switch_estimate hw hj' t X).trans ?_
    rw [h.switch_adjusted hw hj' _ c d h₁ h₂]
    exact he.switch (Alarm.Mass.pos _) (by rw [jump_clock hj'];exact s.grid.unit _ hj') hσ hgap
  rw [Finset.sum_const,nsmul_eq_mul,le_div_iff₀ hp]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hcount hh) hl hp.le
    (mul_nonneg ((Nat.cast_nonneg _).trans hcount) hh)).trans (he.fee hσ)

variable {i : ℕ}

def TightSwitchLaw (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B b C A : ℝ) :=
  ∀ {s : Gauge W φ m B A} {x : State} {R u J y N σ t : ℝ} {i : ℕ}
    (h : s.Room (-A,x,0)) (X : Bloc),
    MeanPath.Interior (s.sample x) P R u → Trajectory.Body.Safe β J A x →
    s.FreeLevel x → s.Shot y → y ≤ -β*A → ‖x.2.1‖ ≤ 1 →
    1 ≤ N → N ≤ A → 0 ≤ σ → ‖forward t x.2.1 X‖ ≤ Real.exp (7*A)*σ →
    (∀ l ∈ Ico i (s.grid.firstFace y), ∀ hl : l < s.grid.k,
      h.MatchedSwitch hl (forward t x.2.1 X) σ b C) →
    Cubic.jumps s.grid.logPoint (h.kineticTrace t X) i (s.grid.firstFace y) ≤ σ/N

theorem tight_switch_laws [Nonempty Ω]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B C : ℝ)
    (hu : β ≤ 1) (hm : m.Profiles) (hb : 0 < b) (hb' : 8*b < 3*β/4) :
    ∀ᶠ A in atTop, TightSwitchLaw W φ m B b C A := by
  obtain ⟨δ,hδ,ht⟩ := spatial_tails q
  obtain ⟨γ,hγ,hp⟩ := marked_panel q
  obtain ⟨c,hc,hv⟩ := tangent_caps W φ m B hm
  obtain ⟨K,hK⟩ := jump_windows hb (zero_lt_one : (0:ℝ) < 1) 0 q.setup.loss.K
  filter_upwards [ht,hp,hv,hK,JetCut.geometry q.beta,Board.switch_ready W φ m B,
    quiet_switches W φ m B hu hb',quiet_budgets hγ hb β C,JetCut.tail_budgets hδ (c+7) b]
    with A hs he hv hw hg hr hq h₀ hf s x R u J y N σ t i h X hi hx fr p hy hx' hn hl hσ hx₀ Hm
  let v := forward t x.2.1 X
  have ha := s.pos
  have hc' : Real.exp (7*A) ≤ Real.exp ((c+7)*A) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hc]) ha.le)
  have hk : ‖Trajectory.Body.kinetic v.2.1‖ ≤ Real.exp ((c+7)*A)*σ :=
    (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
      ((norm_fst_le v.2).trans ((norm_snd_le v).trans
        (hx₀.trans (mul_le_mul_of_nonneg_right hc' hσ)))))
  have hv' : ∀ l ≤ s.grid.k, Capped ν₀ 4 (fun z => h.tangentJet l z v)
      (Real.exp ((c+7)*A)*σ) := by
    intro l hl'
    refine (hv h fr.around (by change A/2 ≤ - -A;linarith only [ha]) hx' v l hl').mono ?_
    rw [add_mul,Real.exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left hx₀ (Real.exp_pos _).le
  refine h.switch_total_tight fr.around X p.bound hn hl hσ hw ?_
  intro l hl' hj
  have h₁ := (s.grid.logPoint_mono (show l+1 ≤ s.grid.firstFace y from hl'.2)).trans (p.arc.1.trans hy)
  have h₂ := hg h₁ ((hr s).2.2 h hj.le (s.grid.arc_right l)).start
  have hπ := h₂.circle
  rw [jump_clock hj] at hπ
  exact h.switch_gap fr.around hj (hr s) (he h hj (hr s) hπ) h₀ hσ (hq hi hx fr p hy h hl'.2)
    (Hm l hl' hj) hs hδ h₂ hf hk hv'

end Room
end Gauge
end Critical.Shield.Method.Vary
