import Critical.TangentDuoTwinLaw
import Critical.TangentDuoTwinBudget
import Critical.AnnulusPowerSpin
import Critical.AnnulusFreeGradientHorizon

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoTwinSupplyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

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

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)

namespace Room
open Shot.Backheat Board FreeSum
variable {κ γ c ξ H : ℝ} {k l : ℕ}

open Metric
local notation "ε₀" => 1/A^12

open Shot Alarm.OffBall Spatial.Quartic Channel Even.Pieces

variable [StandardBorelSpace Ω]

variable [Nonempty Ω]

theorem terminal_kernel (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hpow : Surface16 (plateDepth (frozenExponent q m.H K)) W φ m B)
    (hc : Clipping W φ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hs : DecisionJets W φ m B)
    (hK : Gauge.sensorWidth W φ m B K ≤ m.C) (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K) :
    TerminalKernel W φ m B K := by
  unfold TerminalKernel
  intro c₀
  have hm : 0 < m.C := by
    refine lt_of_lt_of_le ?_ hK
    unfold sensorWidth
    have hh := (frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos zero_lt_one K).choose_spec.choose_spec.2.1
    exact div_pos (by positivity) hh
  obtain ⟨H,d₀,hH,hd₀,hplate⟩ := twin_plate W φ m B K family.profiles
  filter_upwards [charged_horizon W φ m hB family K hc hT hh hδ hβ hs hK hloc,
    terminal_samples16 W φ m hB family K hpow hc hT hh hδ hβ hs hK hloc]
    with R hr hr'
  filter_upwards [hr,hr'] with J hj hj'
  intro θ hθ hu
  obtain ⟨n,γ,c,C,hγ,hc,hC,h⟩ := hj
  obtain ⟨κ₀,hk,hκ,hw⟩ := hj' hθ hu n
  let κ := min κ₀ d₀
  have hk' : 0 < κ := lt_min hk hd₀
  have hb : κ ≤ κ₀ := min_le_left _ _
  have hκ' : 2*κ*m.C ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)) hm.le).trans hκ
  have hξ : 22 ≤ max 0 (historyExponent m+22) :=
    (le_add_of_nonneg_left (historyExponent_nonneg m)).trans (le_max_right _ _)
  filter_upwards [hplate hk' (min_le_right _ _),eventually_ge_atTop (6/(κ/2))] with M hp hM
  have hM' := (div_le_iff₀' (by positivity : 0 < κ/2)).mp hM
  have htend : ∀ᶠ A in atTop, q.setup.loss.K*A ≤ Real.exp (c*A) := by
    filter_upwards [eventually_ge_atTop (4*q.setup.loss.K/c^2),eventually_ge_atTop (0:ℝ)]
      with A hA ha
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < c^2)).mp hA) ha
    have hy : 0 ≤ c*A/2 := by positivity
    have hu := pow_le_pow_left₀ hy ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) 2
    rw [sq (Real.exp _),←Real.exp_add,show c*A/2+c*A/2 = c*A by ring] at hu
    exact le_trans (by linarith only [hh]) hu
  filter_upwards [h,hw,hp,twin_ingress W φ m B family K n hγ hc hC hξ hH hk' hκ' hm hθ hu,
    gradient_budget q.setup φ (show 0 < κ/8 by positivity) hθ C M,
    htend,eventually_ge_atTop (1/β)] with A he hw hp hcost hbudget hbound ha
  intro s x h j hj t ht ht₀ hy hface hx hf heps d h₁ h₂ l v hτ L
  obtain ⟨hA,_,_,hY,_,hcol,_,hvol⟩ := hbudget
  have hA' : 1 ≤ A := by linarith only [hA]
  have hlog := face_before_end hB hy.le hface
  obtain ⟨E,hE,hp₀,hp'⟩ := he h hj.le hlog hx hf
  obtain ⟨F,hF,hμ,hz⟩ := hw h hj.le ht hy.le hface hx hf
  have hβ : 1 ≤ β*A := by rw [mul_comm];exact (div_le_iff₀ q.beta).mp ha
  obtain ⟨hu₀,hu₁,hu₂,hu₃⟩ := h.pulse_scale hj.le ht hy.le hface hβ
  have hu₄ := hu₂.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num : (1:ℝ) ≤ 2))
  have hg := pulse_strength hx (by linarith only [hA])
  have hq := hcost h (by simp) hg.2 hj.le hu₃ (Real.exp_pos _) (hu₂.trans hu₀) hu₄ heps
  have hc' : 0 ≤ frozenExponent q m.H K := by
    rw [frozenExponent_eq]
    linarith only [mul_nonneg (allGain_nn m K) q.setup.loss.pos.le,historyExponent_nonneg m]
  refine ⟨E ∪ F,hE.union hF,(measureReal_union_le _ _).trans
    ((add_le_add hp₀ hμ).trans (terminal_fee hA' hc')),?_⟩
  let T := (E ∪ F) ∪ (h.safe j)ᶜ
  have hb₀ {z} (h₀ : z ∉ T) : z ∈ h.safe j ∧
      h.TightAt hj.le z n K γ c C (max 0 (historyExponent m+22)) :=
    ⟨Classical.byContradiction fun h => h₀ (.inr h),hp' z (fun h => h₀ (.inl (.inl h)))⟩
  have hmirror := h.twin_mirror hj ht (by linarith only [hA]) h₂ hk' hM' hθ
    (hp h (by simp) hj ht ht₀ hy.le h₁ h₂) hq (E:=T) (.of_forall fun z h₀ =>
      ⟨(hb₀ h₀).1,(hb₀ h₀).2,hz z (fun h => h₀ (.inl (.inr h))) hk' hb⟩)
  have hcap : 5*gradientSize A θ^3 ≤ A := by
    have hw : gradientSize A θ^3 ≤ localCap A θ/16 :=
      (le_mul_of_one_le_left (pow_nonneg hY 3) (one_le_pow₀ (by linarith only [abs_nonneg (M*Real.log A)] : (1:ℝ) ≤ 2*(|M*Real.log A|+1)))).trans hvol
    have hh : localCap A θ ≤ A := Real.rpow_le_self_of_one_le hA' (by linarith only [hu])
    linarith only [hw,hh,hA']
  have hb' : (j:ℝ) ≤ Real.exp (c*A) :=
    le_trans (by exact_mod_cast hj.le : (j:ℝ) ≤ s.grid.k) (s.grid.count.trans hbound)
  intro u i
  have hshot := h.twin_kernel hj ht hA' h₂ h₁ hk' hM' hmirror hu₀ hu₄ hu₁
    (nonneg_of_mul_nonneg_left (zero_le_one.trans hg.2) s.pos) hC hY (pow_nonneg hY 3)
    hcol hcap (Real.one_le_exp_iff.mpr (mul_nonneg hc.le s.pos.le)) hb'
    (.of_forall fun z h₀ => ⟨(hb₀ h₀).1,(hb₀ h₀).2.thin_band⟩) u i
  filter_upwards [hshot] with z h₀ h₁ h₂ h₃ h₄
  exact h₀ (fun h => h.elim h₁ (fun e => e h₃)) (fun h => h.elim h₂ (fun e => e h₄))

end Room
end Gauge
end Critical.Shield.Method.Vary
