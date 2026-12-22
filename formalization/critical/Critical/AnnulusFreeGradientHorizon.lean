import Critical.AnnulusFreeGradientBands
import Critical.SpatialWindowAgent
import Critical.TangentThermalSensorWidth
import Critical.TangentThermalSlotEvents



noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance gradientFreeHorizonFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance gradientFreeHorizonSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance gradientFreeHorizonBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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





theorem charged_horizon (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hc : Clipping W φ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hs : DecisionJets W φ m B)
    (hK : Gauge.sensorWidth W φ m B K ≤ m.C) (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K) :
    let ξ := max 0 (historyExponent m+22)
    let ζ₀ := plateDepth (frozenExponent q m.H K)
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ (n : ℕ) (γ c C : ℝ), 0 < γ ∧ 0 < c ∧ 0 ≤ C ∧
      ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
        (h : s.Room (-A,x,0)) {k : ℕ} (hk : k ≤ s.grid.k), s.grid.logPoint k < -β*A →
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ 3 * Real.exp (-(5*ζ₀.val)*A) ∧
          ∀ z ∉ E, h.TightAt hk z n K γ c C ξ := by
  intro ξ ζ₀
  filter_upwards [given_interior W φ q hB zero_lt_one K (le_max_left 0 (historyExponent m+22))
    hK hloc family hc hT hh hδ hβ,gradient_interior W φ m hB family hc hT hh hδ hβ] with R ha hb
  filter_upwards [ha,hb] with J ha hb
  obtain ⟨n,γ,_,hγ,_,hy⟩ := ha zero_lt_one
  obtain ⟨C,c,hC,hd,hz⟩ := hb
  refine ⟨n,γ,c,C,hγ,hd,hC,?_⟩
  filter_upwards [hy,hz,Method.meshes hloc q.setup] with A hv hw hmesh s x h k hk hl hx hf
  have hc : Through (s.rolling A x) P (s.grid.logPoint k) R := by
    apply (s.through s x le_rfl rfl hl).mpr
    exact fun i hi t ht₀ ht₁ => hf i hi t ht₀ (ht₁.trans hl.le)
  have he := (hv h).2
  have hh := hw h
  simp only [neg_neg] at he hh
  have hagr := (hs h hk).1
  obtain ⟨E,hE,hp,hP'⟩ := he s hk le_rfl trivial hl hx hagr hc
  obtain ⟨b,F,hb,hb',hF,hr,hF'⟩ := hh s hk le_rfl trivial hl hx hagr hc
  have hprobe : RateProbes s K := by
    intro i hi y u
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ zero_lt_one y _)
      (hmesh s.grid i hi y u)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  refine ⟨E ∪ F,hE.union hF,?_,fun z hz =>
    ⟨hprobe,hP' z (fun he => hz (Or.inl he)),b,hb,(le_max_right _ _).trans hb',
      hF' z (fun he => hz (Or.inr he))⟩⟩
  have ht := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by linarith only [ζ₀.property] : -(6*ζ₀.val) ≤ -(5*ζ₀.val)) s.pos.le)
  exact (measureReal_union_le _ _).trans (by linarith only [hp,hr,ht])

end Room
end Gauge
end Critical.Shield.Method.Vary
