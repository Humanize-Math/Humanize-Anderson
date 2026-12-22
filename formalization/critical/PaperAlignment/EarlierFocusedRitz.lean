import PaperAlignment.EarlierRateTerms
import PaperAlignment.EarlierRatePhysical

/-! Recover the stronger panel error at the existing sensor width. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedRitzFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2000000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance earlierFocusedRitzSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance earlierFocusedRitzBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small


set_option Elab.async false
open Shot Alarm.OffBall Board

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {γ θ : ℝ}





def focusedExponent (m : Method q.setup) := 3*historyExponent m/2+90

theorem focused_entry_radius {A τ' t h d C R₀ : ℝ} (hA : 16 ≤ A)
    (ht : 0 < t) (hτ'' : τ' ≤ 1) (hh : 0 ≤ h) (hd : 0 < d)
    (hC : 0 < C) (hC' : C ≤ A) (hl : (4*(max 0 (h+22)+56)+4)/d ≤ R₀) :
    C*Real.exp (-d*(R₀*(⌊A⌋₊:ℝ)*t/t))*τ' < Real.exp (-(3*h/2+90+56)*A)^2 := by
  have hc : C < Real.exp A := by linarith only [hC',Real.add_one_le_exp A]
  have h₁ : 15*A/16 ≤ (⌊A⌋₊:ℝ) := by linarith only [hA,Nat.lt_floor_add_one A]
  rw [max_eq_right (by linarith only [hh] : 0 ≤ h+22)] at hl
  have h₂ : (4*(h+22+56)+4)*(15*A/16) ≤ R₀*d*(⌊A⌋₊:ℝ) :=
    mul_le_mul ((div_le_iff₀ hd).mp hl) h₁ (by linarith only [hA]) (by
      linarith only [hh,(div_le_iff₀ hd).mp hl])
  rw [mul_div_cancel_right₀ _ ht.ne']
  refine (mul_le_of_le_one_right (mul_pos hC (Real.exp_pos _)).le hτ'').trans_lt ?_
  refine (mul_lt_mul_of_pos_right hc (Real.exp_pos _)).trans_le ?_
  rw [← Real.exp_add,← Real.exp_nat_mul,Real.exp_le_exp]
  norm_num
  linarith only [h₂,hA,mul_nonneg hh (show 0 ≤ A by linarith only [hA])]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem focused_upgrade {u₀ : ℝ} (g : SensorSetup W φ m B K u₀) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {z : ℕ → Ω} {M C F : ℝ},
      h.Panel hj z M C F → h.Panel hj z M C (Real.exp (-(focusedExponent m)*A)) := by
  let price := frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos zero_lt_one K
  let C := price.choose
  let d := price.choose_spec.choose
  obtain ⟨hC,hd,hh⟩ := price.choose_spec.choose_spec
  let δ := 10*q.setup.δ
  have hδ : 0 < δ := mul_pos (by norm_num) q.setup.pos
  have hπ : ∀ᶠ r in 𝓝[>] (0:ℝ), 2*Real.pi*r ≤ 1 :=
    (show ∀ᶠ r in 𝓝 (0:ℝ), 2*Real.pi*r ≤ 1 from
      (continuous_const.mul continuous_id).continuousAt.eventually
        (ge_mem_nhds (show (2*Real.pi)*(0:ℝ) < 1 by norm_num))).filter_mono nhdsWithin_le_nhds
  have hm := (le_max_right _ _).trans g.width
  filter_upwards [Method.meshes (hπ.and g.localized) q.setup,eventually_ge_atTop C,
    eventually_ge_atTop ((2+4*(K^2/δ + 1))/δ),eventually_ge_atTop (16:ℝ)] with
    A hA hC' ha hA' s w h j hj z M C' F p
  refine ⟨p.ticks,p.one,(Real.exp_pos _).le,?_⟩
  intro x i
  obtain ⟨_,_,ch,_⟩ := p.test x i
  obtain ⟨h₁,h₂⟩ := hA s.grid j hj
  obtain ⟨h₃,h₄⟩ := hh rfl h hj (Frozen.cube hδ q.setup.small) h.frozen_above h₁ h₂ z x i
  have ht := s.grid.pos (j+1)
  have he : 0 ≤ focusedExponent m := by
    have := historyExponent_nonneg m
    unfold focusedExponent
    positivity
  refine ⟨C*Real.exp (-d*(m.C*(⌊A⌋₊:ℝ)*Real.sqrt (s.grid.t (j+1))/Real.sqrt (s.grid.t (j+1)))),
    Real.exp (-(focusedExponent m+56)*A),⟨by positivity,Real.exp_pos _,?_,?_,h₄ _,ch.localize⟩,?_⟩
  · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [he]) s.pos.le)
  · exact focused_entry_radius hA' (Real.sqrt_pos.mpr ht)
      (s.grid.unit _ hj) (historyExponent_nonneg m) hd hC hC' hm
  · exact entry_bound s.pos (s.grid.unit _ hj) h₃ ha

theorem focused_gate_upgrade {u₀ : ℝ} (g : SensorSetup W φ m B K u₀) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {N θ M : ℝ}
      (d : Gauge.Board s w N θ M) {y : ℝ} (e : s.Shot y) {x z z' U F G L c ξ},
      d.RateGates e x z z' U K F G L c ξ →
      d.RateGates e x z z' U K F G L c (focusedExponent m) := by
  filter_upwards [focused_upgrade g] with A ha s w N θ M d y e x z z' U F G L c ξ hg
  intro j hj a hd
  have p := hg j hj a hd
  exact ⟨p.probes,p.cutoff,p.threshold,ha _ _ p.left,ha _ _ p.right,
    p.base,p.input,p.drive,p.vector⟩

#print axioms focused_gate_upgrade
end Room
end Gauge
end Critical.Shield.Method.Vary