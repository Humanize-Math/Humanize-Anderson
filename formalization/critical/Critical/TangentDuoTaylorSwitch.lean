import Critical.TangentDuoCenters

noncomputable section
namespace Critical.Tangent.Cubic.Warm
open PAM4D FixedMass MeasureTheory
open scoped FixedMass
open TwoLoop.Return.Difference.Fourth (even)
set_option maxHeartbeats 260000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Tap → Slot Ω} {Y Z : Channels Ω} {s : ℝ}

theorem switch_warm [IsFiniteMeasure μ] (hu : Line μ U) (hv : Line μ V)
    (hy : bands U = slots s Y) (hz : bands V = slots s Z) (hs : 0 < s) (ht : s ≤ 1) :
    ThermalVariation (paired μ Z - paired μ Y) s s
      (4000257 * (20480*(2048*amount μ (switch Set.univ U V) s))) := by
  have hw : Line μ (switch Set.univ U V) := hv.gap hu MeasurableSet.univ
  have he := ((density_mean hw (le_refl (amount μ (switch Set.univ U V) s))).stencil hs).variation
  change Variation (paired μ (bands (switch Set.univ U V))) s s _ at he
  rw [paired_switch hu hv,hz,hy,smooth_slots,smooth_slots] at he
  have ht' : smooth s (paired μ Z - paired μ Y) =
      smooth s (paired μ Z) - smooth s (paired μ Y) := by
    funext k
    simp only [smooth,Pi.sub_apply,mul_sub]
  rw [← ht'] at he
  exact restore_thermal he hs ht

end Critical.Tangent.Cubic.Warm


namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoTaylorSwitchInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance duoTaylorSwitchTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
theorem switch_warm_price (hj : j < s.grid.k) (σ : ℝ) (X : Bloc) :
    Cubic.ThermalVariation
      (Cubic.paired ν₀ (h.records σ X (j+1) (τ₀)) - Cubic.paired ν₀ (h.records σ X j (τ₀)))
      (radiusTime (τ₀)) (radiusTime (τ₀))
      (4000257*(20480*(2048*h.switchCharge hj (forward σ x.2.1 X)))) := by
  let v := forward σ x.2.1 X
  have hl := s.grid.arc_right j
  have hr := s.grid.arc_left (j+1)
  have hc : radiusTime (τ₀) ≤ 1 := by rw [jump_clock hj]; exact s.grid.unit _ hj
  have hu := h.form_line hw hj.le hl v
  have hv := h.form_line hw hj hr v
  have hm := switch_warm hu hv (h.form_bands hj.le hl σ X) (h.form_bands hj hr σ X)
    (Alarm.Mass.pos _) hc
  rw [jump_charge hu hv] at hm
  exact hm


include hw in
theorem switch_warm_single (X : Bloc) (hj : j < s.grid.k) (hn : 1 ≤ N) (hl : N ≤ A)
    (hσ : 0 ≤ σ) (he : JumpWindow A b C γ q.setup.loss.K K)
    (hg : h.GapAt hj (forward t x.2.1 X) σ b C γ) :
    Cubic.ThermalVariation
      (Cubic.paired ν₀ (h.records t X (j+1) (τ₀)) - Cubic.paired ν₀ (h.records t X j (τ₀)))
      (radiusTime (τ₀)) (radiusTime (τ₀)) (σ/N) := by
  let L₀ := jumpLimit K A b σ
  have hh : 0 ≤ L₀ := by
    have hc := zero_le_one.trans (he.cells zero_lt_one le_rfl).one
    unfold L₀ jumpLimit
    positivity
  have hp := zero_lt_one.trans_le hn
  have hcount : 1 ≤ q.setup.loss.K*A :=
    le_trans (by exact_mod_cast (show 1 ≤ s.grid.k from (Nat.zero_le _).trans_lt hj)) s.grid.count
  obtain ⟨U,V,p,q₁,c,d,h₁,h₂,hgap⟩ := hg
  refine (h.switch_warm_price hw hj t X).weaken ?_ (Alarm.Mass.pos _).le
  rw [h.switch_adjusted hw hj _ c d h₁ h₂]
  refine (he.switch (Alarm.Mass.pos _) (by rw [jump_clock hj];exact s.grid.unit _ hj) hσ hgap).trans ?_
  rw [le_div_iff₀ hp]
  exact (mul_le_mul (le_mul_of_one_le_left hh hcount) hl hp.le
    (mul_nonneg (zero_le_one.trans hcount) hh)).trans (he.fee hσ)

variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual

def WarmSwitchLaw (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B b C A : ℝ) :=
  ∀ {s : Gauge W φ m B A} {x : State} {R u J y N σ t : ℝ} {i : ℕ}
    (h : s.Room (-A,x,0)) (X : Bloc),
    MeanPath.Interior (s.sample x) P R u → Trajectory.Body.Safe β J A x →
    s.FreeLevel x → s.Shot y → y ≤ -β*A → ‖x.2.1‖ ≤ 1 →
    1 ≤ N → N ≤ A → 0 ≤ σ → ‖forward t x.2.1 X‖ ≤ Real.exp (7*A)*σ →
    i < s.grid.firstFace y → ∀ hi : i < s.grid.k,
      h.RawSwitch hi (forward t x.2.1 X) σ b C →
      let z := s.grid.logPoint (i+1)
      Cubic.ThermalVariation
        (Cubic.paired ν₀ (h.records t X (i+1) z) - Cubic.paired ν₀ (h.records t X i z))
        (radiusTime z) (radiusTime z) (σ/N)

theorem warm_switch_laws
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B C : ℝ)
    (hu : β ≤ 1) (hm : m.Profiles) (hb : 0 < b) (hb' : 8*b < 3*β/4) :
    ∀ᶠ A in atTop, WarmSwitchLaw W φ m B b C A := by
  obtain ⟨D,hmatch⟩ := match_laws W φ m B C hm
  obtain ⟨δ,hδ,ht⟩ := spatial_tails q
  obtain ⟨γ,hγ,hp⟩ := marked_panel q
  obtain ⟨c,hc,hv⟩ := tangent_caps W φ m B hm
  obtain ⟨K,hK⟩ := jump_windows hb (zero_lt_one : (0:ℝ) < 1) 0 q.setup.loss.K
  filter_upwards [hmatch,ht,hp,hv,hK,JetCut.geometry q.beta,Board.switch_ready W φ m B,
    quiet_switches W φ m B hu hb',quiet_budgets hγ hb β D,JetCut.tail_budgets hδ (c+7) b]
    with A hmatch hs he hv hw hg hr hq h₀ hf s x R u J y N σ t l h X hi hx fr p hy hx' hn hl hσ hx₀ hl' hj Hm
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
  refine h.switch_warm_single fr.around X hj hn hl hσ hw ?_
  have h₁ := (s.grid.logPoint_mono (show l+1 ≤ s.grid.firstFace y from hl')).trans (p.arc.1.trans hy)
  have h₂ := hg h₁ ((hr s).2.2 h hj.le (s.grid.arc_right l)).start
  have hπ := h₂.circle
  rw [jump_clock hj] at hπ
  exact h.switch_gap fr.around hj (hr s) (he h hj (hr s) hπ) h₀ hσ (hq hi hx fr p hy h hl')
    (hmatch h hj fr.around hx' hσ hx₀ Hm) hs hδ h₂ hf hk hv'

end Room
end Gauge
end Critical.Shield.Method.Vary


