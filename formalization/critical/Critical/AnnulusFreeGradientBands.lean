import Critical.AnnulusFreeGradientCharged
import Critical.AnnulusFreeGradientDense



noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance gradientFreeBandsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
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
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance gradientFreeBandsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance gradientFreeBandsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small


set_option Elab.async false
open Shot Alarm.OffBall

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {γ θ : ℝ}





def TightAt (h : s.Room w) {k : ℕ} (hk : k ≤ s.grid.k) (z : ℕ → Ω)
    (n : ℕ) (K γ c C ξ : ℝ) :=
  RateProbes s K ∧
  h.PrefixControlAt hk z n (Real.exp (2*γ*A)^2) (Real.exp (-γ*A))
    (Real.exp (saving γ n*A)) (Real.exp (-ξ*A)) ∧
  ∃ b : ℝ, 1 ≤ b ∧ Real.exp (c*A) ≤ b ∧
    ThinPrefix s.grid (fun i => h.frozenMask i z) k (b+2) C

theorem charged_bands (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hb : 0 < B) {ξ : ℝ} (hξ : 0 ≤ ξ)
    {b : ℝ} (hb' : 0 < b) (K : ℝ) :
    let L := (4*(ξ+56)+4)/
      (frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos hb' K).choose_spec.choose
    ∀ {m : Method q.setup}, L ≤ m.C →
      (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Family m →
      ∀ {ζ₀ : Spatial.Deep.Depth}, Clipping W φ (64*ζ₀.val) B →
      TalentiSharpSobolev4 → 103 < m.H → q.δ ≤ β → β ≤ 1/100000000 →
      (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ (n : ℕ) (γ c C : ℝ), 0 < γ ∧ 0 < c ∧ 0 ≤ C ∧
        ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (hw : ∀ᶠ u in 𝓝 w, s.Room u)
          {k : ℕ} (hk : k ≤ s.grid.k), w ∈ Plate β J A → s.grid.logPoint k ≤ -A/100 →
          (∀ {u} (d : s.Room u), d.AgreesAt k) →
          Through (s.rolling (-w.1) w.2.1) P (s.grid.logPoint k) R →
          ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ 3 * Real.exp (-(5*ζ₀.val)*A) ∧
            ∀ z ∉ E, hw.self_of_nhds.TightAt hk z n K γ c C ξ := by
  intro L m hm hp hf ζ₀ hc hT hh hδ hu hg
  have ha := charged_plate W φ q hb hξ hb' K hm hp hf hc hT hh hδ hu hg
  have hb₀ := gradient_plate W φ m hb hf hc hT hh hδ hu hg
  filter_upwards [ha,hb₀] with R ha hb₀
  filter_upwards [ha,hb₀] with J ha hb₀
  obtain ⟨n,γ,hγ,hy⟩ := ha
  obtain ⟨C,c,hC,hc,hz⟩ := hb₀
  refine ⟨n,γ,c,C,hγ,hc,hC,?_⟩
  filter_upwards [hy,hz] with A hy hz s w hw k hk hP hl h₁ h₂
  obtain ⟨E,hE,hp,hk',hP'⟩ := hy hw hk hP hl h₁ h₂
  obtain ⟨b,F,hb,hb',hF,hr,hF'⟩ := hz hw hk hP hl h₁ h₂
  refine ⟨E ∪ F,hE.union hF,?_,fun z hz =>
    ⟨hk',hP' z (fun he => hz (Or.inl he)),b,hb,(le_max_right _ _).trans hb',
      hF' z (fun he => hz (Or.inr he))⟩⟩
  have ht := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by linarith only [ζ₀.property] : -(6*ζ₀.val) ≤ -(5*ζ₀.val)) s.pos.le)
  exact (measureReal_union_le _ _).trans (by linarith only [hp,hr,ht])

end Room
end Gauge
end Critical.Shield.Method.Vary
